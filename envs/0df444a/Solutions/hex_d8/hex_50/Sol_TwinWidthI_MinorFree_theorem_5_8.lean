-- Prove2me | solution 1 for TwinWidthI.MinorFree.theorem_5_8
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:44:32.819818+00:00
-- url     : https://prove2.me/submissions/0c2f3ad4-2c21-4eb3-afbc-88ac24c33a77

import Mathlib
import Definitions.hex_79.hex_d1.Def_TwinWidthI_GridThm_Setting
import Theorems.hex_12.hex_a2.Thm_TwinWidthI_GridThm_lemma_5_6
import Theorems.hex_bd.hex_4c.Thm_TwinWidthI_GridThm_row_types_le
import Definitions.hex_31.hex_c4.Def_TwinWidthI_MinorFree_Setting
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical
namespace TGrid

abbrev RelN := ℕ → ℕ → Prop
def Grid (r k : ℕ) (E : RelN) : Prop :=
  ∃ x y : ℕ → ℕ → ℕ, (∀ i < r, ∀ j < k, E (x i j) (y i j)) ∧
    (∀ i < r, ∀ j < k, ∀ i' < r, ∀ j' < k, i < i' → x i j < x i' j') ∧
    (∀ i < r, ∀ j < k, ∀ i' < r, ∀ j' < k, j < j' → y i j < y i' j')

variable {r k : ℕ} {E F : RelN}

lemma Grid.mono (h : Grid r k E) (hEF : ∀ x y, E x y → F x y) : Grid r k F := by
  obtain ⟨x,y,hx,ha,hb⟩ := h
  exact ⟨x,y,fun i hi j hj => hEF _ _ (hx i hi j hj),ha,hb⟩

lemma Grid.flip (h : Grid r k E) : Grid k r (fun x y => E y x) := by
  obtain ⟨x,y,hx,ha,hb⟩ := h
  exact ⟨fun i j => y j i, fun i j => x j i, fun i hi j hj => hx j hj i hi,
    fun i hi j hj u hu v hv => hb j hj i hi v hv u hu,
    fun i hi j hj u hu v hv => ha j hj i hi v hv u hu⟩

lemma Grid.lift {f g : ℕ → ℕ} (h : Grid r k E) (hf : Monotone f) (hg : Monotone g)
    (hp : ∀ a b, E a b → ∃ x y, F x y ∧ f x = a ∧ g y = b) : Grid r k F := by
  obtain ⟨x,y,hx,ha,hb⟩ := h
  have : ∀ i j, ∃ a b, i < r → j < k → F a b ∧ f a = x i j ∧ g b = y i j := by
    intro i j
    by_cases p : i < r ∧ j < k
    · obtain ⟨a,b,H⟩ := hp _ _ (hx i p.1 j p.2)
      exact ⟨a,b,fun _ _ => H⟩
    · exact ⟨0,0,fun u v => (p ⟨u,v⟩).elim⟩
  choose a b hab using this
  refine ⟨a,b,fun i hi j hj => (hab i j hi hj).1,?_,?_⟩
  · intro i hi j hj u hu v hv lt
    apply hf.reflect_lt
    rw [(hab i j hi hj).2.1,(hab u v hu hv).2.1]
    exact ha i hi j hj u hu v hv lt
  · intro i hi j hj u hu v hv lt
    apply hg.reflect_lt
    rw [(hab i j hi hj).2.2,(hab u v hu hv).2.2]
    exact hb i hi j hj u hu v hv lt

def sub (E : RelN) (R C : Finset ℕ) : RelN := fun i j => i ∈ R ∧ j ∈ C ∧ E i j
def line (E : RelN) (i : ℕ) (C : Finset ℕ) := C.filter (E i)

variable {R C D : Finset ℕ}

lemma extend (hk : 0 < k) (h : Grid r k (sub E R C)) (a : ℕ)
    (hd : ∀ i ∈ R, ∃ y ∈ D, E i y)
    (hsep : ((∀ y ∈ C, y < a) ∧ (∀ y ∈ D, a ≤ y)) ∨
      ((∀ y ∈ D, y < a) ∧ (∀ y ∈ C, a ≤ y))) :
    Grid r (k+1) (sub E R (C ∪ D)) := by
  obtain ⟨x,y,hx,ha,hb⟩ := h
  have : ∀ i, ∃ z, i < r → z ∈ D ∧ E (x i 0) z := by
    intro i
    by_cases p : i < r
    · obtain ⟨z,hz⟩ := hd _ (hx i p 0 hk).1
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun q => (p q).elim⟩
  choose z hz using this
  have aux : ∀ p : ℕ → Prop, ∀ f : ℕ → ℕ, (∀ j < k+1, f j < k) →
      (∀ j < k+1, p j → f j = 0) →
      (∀ i < r, ∀ j < k+1, ∀ u < r, ∀ v < k+1, j < v →
        (if p j then z i else y i (f j)) < (if p v then z u else y u (f v))) →
      Grid r (k+1) (sub E R (C ∪ D)) := by
    intro p f hf hp hy
    refine ⟨fun i j => x i (f j),fun i j => if p j then z i else y i (f j),?_,
      fun i hi j hj u hu v hv => ha i hi _ (hf j hj) u hu _ (hf v hv),hy⟩
    intro i hi j hj
    have H := hx i hi _ (hf j hj)
    refine ⟨H.1,?_⟩
    dsimp only; split
    · rename_i h
      rw [hp j hj h]
      exact ⟨mem_union_right _ (hz i hi).1,(hz i hi).2⟩
    exact ⟨mem_union_left _ H.2.1,H.2.2⟩
  rcases hsep with ⟨l,s⟩|⟨l,s⟩
  · apply aux (· = k) (fun j => if j = k then 0 else j)
    · intro j hj
      split <;> omega
    · intro j _ hj; rw [if_pos hj]
    intro i hi j hj u hu v hv jv
    have hjk : j < k := by omega
    simp only [if_neg hjk.ne]
    by_cases e : v = k
    · rw [if_pos e]
      exact lt_of_lt_of_le (l _ (hx i hi j hjk).2.1) (s _ (hz u hu).1)
    rw [if_neg e, if_neg e]
    exact hb i hi j hjk u hu v (by omega) jv
  · apply aux (· = 0) (· - 1) (by intros; omega) (by intros; omega)
    intro i hi j hj u hu v hv jv
    rw [if_neg (show v ≠ 0 by omega)]
    by_cases e : j = 0
    · rw [if_pos e]
      exact lt_of_lt_of_le (l _ (hz i hi).1) (s _ (hx u hu (v-1) (by omega)).2.1)
    rw [if_neg e]
    exact hb i hi _ (by omega) u hu _ (by omega) (by omega)


def cost (E : RelN) (k : ℕ) (C : Finset ℕ) (i : ℕ) := (line E i C).card ^ 2 - 4 ^ k

lemma cost0 (h : ¬ Grid r 1 (sub E R C)) : ∑ i ∈ R, cost E 0 C i ≤ r * C.card ^ 2 := by
  let S := R.filter (fun i => (line E i C).Nonempty)
  have small : S.card ≤ r := by
    by_contra! H
    let x (i : ℕ) := if hi : i < S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else 0
    have aux : ∀ i, ∃ j, i < r → sub E R C (x i) j := by
      intro i
      by_cases hi : i < r
      · have hx : x i ∈ S := by
          unfold x
          rw [dif_pos (by omega)]
          exact orderEmbOfFin_mem _ _ _
        obtain ⟨h1,y,hy⟩ := mem_filter.mp hx
        exact ⟨y, fun _ => ⟨h1,mem_filter.mp hy⟩⟩
      exact ⟨0, fun u => (hi u).elim⟩
    choose y hy using aux
    apply h
    refine ⟨fun i _ => x i,fun i _ => y i,fun i hi _ _ => hy i hi,?_,by intros; omega⟩
    intro i hi j hj a ha b hb ia
    dsimp only [x]
    rw [dif_pos (by omega),dif_pos (by omega)]
    exact (S.orderEmbOfFin rfl).strictMono ia
  have eq : ∑ i ∈ S, cost E 0 C i = ∑ i ∈ R, cost E 0 C i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hh
    have : line E i C = ∅ := not_nonempty_iff_eq_empty.mp (fun t => hh (mem_filter.mpr ⟨hi,t⟩))
    simp [cost,this]
  rw [← eq]
  exact (sum_le_card_nsmul _ _ (C.card ^ 2) (fun i _ =>
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (card_filter_le _ _) _))).trans
      (by rw [smul_eq_mul]; gcongr)

lemma point (u v w a : ℕ) (hw : w ≤ u+v) :
    w^2 - (4*a) ≤ (u^2-4*a) + (v^2-4*a) +
      (if 0 < v then 2*(u^2-a) else 0) + (if 0 < u then 2*(v^2-a) else 0) := by
  have h : w^2 ≤ (u+v)^2 := Nat.pow_le_pow_left hw _
  rcases Nat.eq_zero_or_pos u with hu|hu
  · subst u; simp at h; omega
  rcases Nat.eq_zero_or_pos v with hv|hv
  · subst v; simp at h; omega
  rw [if_pos hv, if_pos hu]
  have : w^2 ≤ 2*u^2 + 2*v^2 := by rcases le_total u v with l|l <;> nlinarith [Nat.mul_le_mul_right (v-u) l, Nat.mul_le_mul_right (u-v) l, Nat.sub_add_cancel l]
  omega

lemma energy (r d k a : ℕ) (h : ¬ Grid r (k+1) (sub E R (Ico a (a+2^d)))) :
    ∑ i ∈ R, cost E k (Ico a (a+2^d)) i ≤ r * 2^k * (2^d)^2 := by
  induction d generalizing k a R with
  | zero =>
    have eq : ∑ i ∈ R, cost E k (Ico a (a+2^0)) i = 0 := by
      apply sum_eq_zero
      intro i _
      apply Nat.sub_eq_zero_of_le
      have h1 : #(line E i (Ico a (a+2^0))) ≤ 1 := (card_filter_le _ _).trans (by simp)
      exact (Nat.pow_le_pow_left h1 2).trans (by rw [one_pow]; exact Nat.one_le_pow _ _ (by decide))
    rw [eq]; omega
  | succ d ih =>
    cases k with
    | zero => simpa using cost0 h
    | succ k =>
      let L := Ico a (a+2^d)
      let D := Ico (a+2^d) (a+2^d+2^d)
      have e : Ico a (a+2^(d+1)) = L ∪ D := by
        unfold L D
        rw [Ico_union_Ico_eq_Ico (Nat.le_add_right ..) (Nat.le_add_right ..),pow_succ,mul_two,add_assoc]
      rw [e] at h ⊢
      let S (Y : Finset ℕ) := R.filter (fun i => 0 < (line E i Y).card)
      have p (Y : Finset ℕ) (i : ℕ) (hi : i ∈ S Y) : ∃ y ∈ Y, E i y := by
        obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hi).2
        exact ⟨y,mem_filter.mp hy⟩
      have l := ih (R:=R) (k+1) a (fun g => h (g.mono (fun x y H =>
        ⟨H.1,mem_union_left _ H.2.1,H.2.2⟩)))
      have v := ih (R:=R) (k+1) (a+2^d) (fun g => h (g.mono (fun x y H =>
        ⟨H.1,mem_union_right _ H.2.1,H.2.2⟩)))
      have sep : (∀ y ∈ L, y < a+2^d) ∧ ∀ y ∈ D, a+2^d ≤ y :=
        ⟨fun _ H => (mem_Ico.mp H).2,fun _ H => (mem_Ico.mp H).1⟩
      have ll := ih (R:=S D) k a (fun g => h ((extend (by omega) g _ (p D) (.inl sep)).mono
        (fun _ _ H => ⟨(mem_filter.mp H.1).1,H.2⟩)))
      have vv := ih (R:=S L) k (a+2^d) (fun g => h ((extend (by omega) g _ (p L) (.inr sep)).mono
        (fun _ _ H => ⟨(mem_filter.mp H.1).1,union_comm D L ▸ H.2⟩)))
      calc
        _ ≤ (∑ i ∈ R, cost E (k+1) L i) + (∑ i ∈ R, cost E (k+1) D i) +
            2 * (∑ i ∈ S D, cost E k L i) + 2 * (∑ i ∈ S L, cost E k D i) := by
          unfold S
          simp only [mul_sum,sum_filter,← sum_add_distrib, mul_ite, mul_zero]
          apply sum_le_sum
          intro i _
          unfold cost
          rw [pow_succ' 4 k,show line E i (L ∪ D) = line E i L ∪ line E i D from filter_union ..]
          exact point _ _ _ _ (card_union_le ..)
        _ ≤ _ := by
          refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l v)
            (Nat.mul_le_mul_left 2 ll)) (Nat.mul_le_mul_left 2 vv)).trans ?_
          rw [pow_succ,pow_succ]; exact le_of_eq (by ring)
end TGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical
namespace TGrid
variable {E : RelN} {r k B : ℕ}
def tile (B i : ℕ) := Ico (i*B) (i*B+B)
def flipR (E : RelN) : RelN := fun i j => E j i
def strip (E : RelN) (B : ℕ) : RelN := fun i y => ∃ x ∈ tile B i, E x y
def box (E : RelN) (B : ℕ) : RelN := fun i j => ∃ y ∈ tile B j, strip E B i y
def mass (E : RelN) (S T : Finset ℕ) : ℕ := ∑ x ∈ S, ∑ y ∈ T, if E x y then 1 else 0
def total (E : RelN) (n : ℕ) := mass E (range n) (range n)

lemma tile_div (hB : 0 < B) {i x : ℕ} (hx : x ∈ tile B i) : x / B = i := by
  obtain ⟨l,u⟩ := mem_Ico.mp hx
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB).mpr
    (by rwa [Nat.succ_mul]))) ((Nat.le_div_iff_mul_le hB).mpr l)

lemma strip_free (hB : 0 < B) (h : ¬ Grid r r E) : ¬ Grid r r (strip E B) := by
  intro hg
  apply h
  apply hg.lift (f:=(· / B)) (g:=id) (fun _ _ le => Nat.div_le_div_right le) monotone_id
  rintro i y ⟨x,hx,he⟩
  exact ⟨x,y,he,tile_div hB hx,rfl⟩

lemma box_free (hB : 0 < B) (h : ¬ Grid r r E) : ¬ Grid r r (box E B) :=
  fun g => strip_free (E:=flipR (strip E B)) hB (fun l => strip_free hB h l.flip) g.flip

lemma splitSum (B q : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (q*B), f x = ∑ i ∈ range q, ∑ x ∈ tile B i, f x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,← sum_range_add_sum_Ico _ (Nat.le_add_right (q*B) B),ih,sum_range_succ]
    rfl

lemma blocks (q B : ℕ) (E : RelN) :
    total E (q*B) = ∑ i ∈ range q, ∑ j ∈ range q, mass E (tile B i) (tile B j) := by
  unfold total mass
  rw [splitSum]
  apply sum_congr rfl
  intro i _
  simp_rw [splitSum B q]
  rw [sum_comm]

lemma mass_le (E : RelN) (S T : Finset ℕ) :
    mass E S T ≤ #{x ∈ S | ∃ y ∈ T, E x y} * #{y ∈ T | ∃ x ∈ S, E x y} := by
  unfold mass
  simp only [sum_boole,Nat.cast_id]
  let U := S.filter (fun x => ∃ y ∈ T, E x y)
  rw [← show ∑ x ∈ U, #(T.filter (E x)) = ∑ x ∈ S, #(T.filter (E x)) from by
    apply sum_subset (filter_subset ..)
    intro x hx h
    by_contra! p
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero p)
    exact h (mem_filter.mpr ⟨hx,y,mem_filter.mp hy⟩)]
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,x,(mem_filter.mp hx).1,(mem_filter.mp hy).2⟩

def vcost (E : RelN) (k B i j : ℕ) := cost (strip E B) k (tile B j) i

lemma block_bound (E : RelN) (k B i j : ℕ) :
    2 * mass E (tile B i) (tile B j) ≤
    2 * 4^k * (if box E B i j then 1 else 0) + vcost E k B i j + vcost (flipR E) k B j i := by
  by_cases h : box E B i j
  · rw [if_pos h, mul_one]
    let X := #(line (strip (flipR E) B) j (tile B i))
    let Y := #(line (strip E B) i (tile B j))
    have hl : mass E (tile B i) (tile B j) ≤ X*Y := by
      refine (mass_le E (tile B i) (tile B j)).trans (Nat.mul_le_mul ?_ ?_) <;>
        (apply card_le_card; intro x p; obtain ⟨u,v⟩ := mem_filter.mp p; exact mem_filter.mpr ⟨u,v⟩) 
    have ha : 2 * mass E (tile B i) (tile B j) ≤ X^2 + Y^2 :=
      (Nat.mul_le_mul_left 2 hl).trans (by rw [← mul_assoc]; exact two_mul_le_add_sq ..)
    change _ ≤ 2 * 4^k + (Y^2 - 4^k) + (X^2 - 4^k)
    omega
  · have hz : mass E (tile B i) (tile B j) = 0 := by
      apply sum_eq_zero
      intro x hx
      apply sum_eq_zero
      exact fun y hy => if_neg (fun p => h ⟨y, hy, x, hx, p⟩)
    rw [hz]; omega

lemma vcost_bound (d q : ℕ) (h : ¬ Grid (k+1) (k+1) E) :
    ∑ i ∈ range q, ∑ j ∈ range q, vcost E k (2^d) i j ≤
    q * ((k+1) * 2^k * (2^d)^2) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (by rw [card_range, smul_eq_mul]))
  intro j _
  exact energy (k+1) d k (j*2^d) (fun g => strip_free (B:=2^d) (by positivity) h
    (g.mono (fun _ _ H => H.2.2)))

lemma step (d q : ℕ) (h : ¬ Grid (k+1) (k+1) E) :
    total E (q*2^d) ≤ 4^k * total (box E (2^d)) q + q * ((k+1) * 2^k * (2^d)^2) := by
  rw [blocks]
  have h1 := vcost_bound d q h
  have h2 := vcost_bound (E:=flipR E) d q (k:=k) (fun hg => h hg.flip)
  rw [sum_comm] at h2
  have hp := sum_le_sum (s:= range q) (fun i _ => sum_le_sum (s:=range q)
    (fun j _ => block_bound E k (2^d) i j))
  simp only [sum_add_distrib,← mul_sum] at hp
  unfold total mass
  unfold mass at hp
  rw [mul_assoc] at hp
  omega


lemma fringe (E : RelN) (n b : ℕ) (hb : b ≤ n) :
    total E n ≤ total E b + 2 * (n-b)*n := by
  unfold total mass
  rw [← sum_range_add_sum_Ico _ hb]
  have hu (x : ℕ) (T : Finset ℕ) : (∑ y ∈ T, if E x y then 1 else 0) ≤ #T := by
    rw [sum_boole,Nat.cast_id]
    exact card_filter_le ..
  have hl : (∑ x ∈ Ico b n, ∑ y ∈ range n, if E x y then 1 else 0) ≤ (n-b)*n :=
    (sum_le_sum (fun x _ => hu x (range n))).trans (by simp)
  have hh : (∑ x ∈ range b, ∑ y ∈ range n, if E x y then 1 else 0) ≤
      (∑ x ∈ range b, ∑ y ∈ range b, if E x y then 1 else 0) + n*(n-b) := by
    simp_rw [← sum_range_add_sum_Ico (fun y => if E _ y then 1 else 0) hb, sum_add_distrib]
    exact Nat.add_le_add_left ((sum_le_sum (fun x _ => hu x (Ico b n))).trans
      (by simp; gcongr)) _
  nlinarith

def density (k : ℕ) := 2 * (2^(2*k+1)) * ((k+1) * 2^k + 2)

lemma sparse (k n : ℕ) (h : ¬ Grid (k+1) (k+1) E) :
    total E n ≤ density k * n := by
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,total,mass]
    let d := 2*k+1
    let B : ℕ := 2^d
    have e : B = 2*4^k := by unfold B d; rw [pow_succ',pow_mul]; rfl
    have hB : 1 < B := by rw [e]; have : 0 < (4:ℕ)^k := by positivity
                          omega
    let q := n / B
    have l : q*B ≤ n := Nat.div_mul_le_self .. 
    have rem : n-q*B ≤ B := by
      have hrem : n < (q+1)*B := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self q)
      rw [add_mul,one_mul] at hrem; omega
    have hq := ih q (Nat.div_lt_self (by omega) hB) (box_free (by omega : 0 < B) h)
    have ht := step d q h
    calc
      _ ≤ total E (q*B) + 2*(n-q*B)*n := fringe E n (q*B) l
      _ ≤ (4^k * (density k * q) + q*((k+1)*2^k*B^2)) + 2*B*n :=
        Nat.add_le_add (ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)) (by gcongr)
      _ = (B*((k+1)*2^k+2) + B*((k+1)*2^k))*(q*B) + 2*B*n := by
        change (4^k * (2 * B * _ * q) + _) + _ = _
        rw [e]; ring
      _ ≤ (B*((k+1)*2^k+2) + B*((k+1)*2^k))*n + 2*B*n := by gcongr
      _ = density k*n := by unfold density; unfold B d; ring

open TwinWidthI.GridThm
lemma density_lt (k : ℕ) : 12 * (density k : ℝ) < cMT (k+1) := by
  unfold density cMT
  push_cast
  rw [pow_succ' (2:ℝ) (2*k),show 4*(k+1) = 2*k+k+k+4 by omega,
    pow_add _ _ 4,pow_add _ _ k,pow_add _ _ k]
  let x := (2:ℝ)^k
  let y := (2:ℝ)^(2*k)
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hy : 0 < y := by unfold y; positivity
  have a : 48 * (((k:ℝ)+1)*x+2) ≤ 48*((k:ℝ)+3)*x := by linarith
  have b : 48*((k:ℝ)+3) < 8/3 * (k+1+1:ℝ)^2 * 16 := by nlinarith
  have e := mul_lt_mul_of_pos_right (a.trans_lt (mul_lt_mul_of_pos_right b (by linarith : 0 < x)))
    (show 0 < y*x by positivity)
  have f := mul_le_mul_of_nonneg_left hx (show 0 ≤ 48 * (((k:ℝ)+1)*x+2)*y by positivity)
  unfold x y at *
  linarith
end TGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm
namespace TGrid
variable {n m t : ℕ} {E : RelN}

lemma cover (ht : 0 < t) (P : ℕ → Fin n → Prop) (hp : ∀ i < t, ∃ x, P i x)
    (hs : ∀ i < t, ∀ j < t, i < j → ∀ x y, P i x → P j y → x < y) :
    ∃ r, IsCutSeq t n r ∧ ∀ i : Fin t, ∀ x, P i x → x ∈ cutPart r i := by
  let S (i : ℕ) := univ.filter (P i)
  have ne (i : ℕ) (hi : i < t) : (S i).Nonempty := by
    obtain ⟨x,hx⟩ := hp i hi
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  let r (i : Fin (t+1)) := if h : i.val < t then
    (if i.val = 0 then 0 else ((S i).min' (ne i h)).val) else n
  have hr (i : Fin t) (x : Fin n) (hx : P i x) : r i.castSucc ≤ x.val ∧ x.val < r i.succ := by
    simp only [r,Fin.val_castSucc,Fin.val_succ,dif_pos i.isLt]
    constructor
    · split
      · omega
      exact (S i).min'_le _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
    split
    · rename_i a
      rw [if_neg (by omega)]
      exact hs i i.isLt _ a (by omega) x _ hx
        (mem_filter.mp ((S _).min'_mem (ne _ a))).2
    exact x.isLt
  refine ⟨r,⟨Fin.strictMono_iff_lt_succ.mpr ?_,by simp [r,ht],by simp [r]⟩,
    fun i x hx => mem_filter.mpr ⟨mem_univ _,hr i x hx⟩⟩
  intro i
  obtain ⟨x,hx⟩ := hp i i.isLt
  exact lt_of_le_of_lt (hr i x hx).1 (hr i x hx).2

lemma envelope (ht : 0 < t) (x : ℕ → ℕ → ℕ) (R : ℕ → Finset (Fin n))
    (hn : ∀ i < t, ∀ j < t, (R (x i j)).Nonempty)
    (hs : ∀ i < t, ∀ j < t, ∀ u < t, ∀ v < t, i < u →
      ∀ a ∈ R (x i j), ∀ b ∈ R (x u v), a < b) :
    ∃ r, IsCutSeq t n r ∧ ∀ i j : Fin t, R (x i j) ⊆ cutPart r i := by
  obtain ⟨r,h,hp⟩ := cover ht (fun i a => ∃ j < t, a ∈ R (x i j)) (by
    intro i hi
    obtain ⟨a,ha⟩ := hn i hi 0 ht
    exact ⟨a,0,ht,ha⟩) (by
    rintro i hi u hu iu a b ⟨j,hj,ha⟩ ⟨v,hv,hb⟩
    exact hs i hi j hj u hu v hv iu a ha b hb)
  exact ⟨r,h,fun i j _ ha => hp i _ ⟨j,j.isLt,ha⟩⟩

end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm
namespace TGrid
abbrev Part (n : ℕ) := Finpartition (univ : Finset (Fin n))
variable {n : ℕ} {P : Part n}
structure Enum (P : Part n) (f : ℕ → Finset (Fin n)) : Prop where
  mem : ∀ i < P.parts.card, f i ∈ P.parts
  empty : ∀ i, P.parts.card ≤ i → f i = ∅
  all : ∀ X ∈ P.parts, ∃ i < P.parts.card, f i = X
  ord : ∀ i j, i < j → ∀ x ∈ f i, ∀ y ∈ f j, x < y

lemma enumerate (hp : IsDivision P) : ∃ f, Enum P f := by
  obtain ⟨s,_,hs⟩ := P.exists_subset_part_bijOn
  have he : s.card = P.parts.card := by simpa using hs.ncard_eq
  let e := s.orderEmbOfFin he
  have mem (i : Fin P.parts.card) : e i ∈ s := orderEmbOfFin_mem .. 
  let f (i : ℕ) := if h : i < P.parts.card then P.part (e ⟨i,h⟩) else ∅
  refine ⟨f,fun i hi => by simp only [f,dif_pos hi]; exact P.part_mem.mpr (mem_univ _),
    fun i hi => dif_neg (by omega),?_,?_⟩
  · intro X hX
    obtain ⟨x,hx,rfl⟩ := hs.surjOn hX
    obtain ⟨i,hi⟩ : ∃ i, e i = x := by
      change x ∈ Set.range e
      simpa [e] using hx
    exact ⟨i,i.isLt,by simp [f,i.isLt,hi]⟩
  intro i j hij x hx y hy
  by_cases hj : j < P.parts.card
  · have hi : i < P.parts.card := by omega
    simp only [f,dif_pos hi,dif_pos hj] at hx hy
    let a : Fin P.parts.card := ⟨i,hi⟩
    let b : Fin P.parts.card := ⟨j,hj⟩
    have lt : e a < e b := e.strictMono hij
    have na := P.part_mem.mpr (mem_univ (e a))
    have nb := P.part_mem.mpr (mem_univ (e b))
    have ma := P.mem_part_self.mpr (mem_univ (e a))
    have mb := P.mem_part_self.mpr (mem_univ (e b))
    have ne : P.part (e a) ≠ P.part (e b) := fun hh => lt.ne (hs.injOn (mem a) (mem b) hh)
    by_contra! yx
    rcases le_total (e a) y with l|l
    · exact ne (P.eq_of_mem_parts na nb (hp _ na _ ma x hx y l yx) hy)
    · exact ne (P.eq_of_mem_parts na nb ma (hp _ nb _ hy _ mb _ l lt.le))
  simp [f,hj] at hy

variable {f : ℕ → Finset (Fin n)}
lemma Enum.ne (h : Enum P f) {i : ℕ} (hi : i < P.parts.card) : (f i).Nonempty :=
  P.nonempty_of_mem_parts (h.mem i hi)
lemma Enum.bound (h : Enum P f) {i : ℕ} {x : Fin n} (hx : x ∈ f i) : i < P.parts.card := by
  by_contra! p
  rw [h.empty i p] at hx
  simp at hx

def pair (f : ℕ → Finset (Fin n)) (i : ℕ) := f i ∪ f (i+1)

lemma Enum.sep (h : Enum P f) {i j : ℕ} (hij : i+1 < j) :
    ∀ x ∈ pair f i, ∀ y ∈ pair f j, x < y := by
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
    exact h.ord _ _ (by omega) x hx y hy

lemma Enum.next (h : Enum P f) {a b : Fin n} {i j : ℕ} (ha : a ∈ f i) (hb : b ∈ f j)
    (hab : a.val + 1 = b.val) (hne : f i ≠ f j) : j = i+1 := by
  have ij : i < j := by
    rcases lt_trichotomy i j with l|l|l
    · exact l
    · exact (hne (congrArg _ l)).elim
    have := h.ord _ _ l _ hb _ ha
    omega
  by_contra hq
  obtain ⟨x,hx⟩ := h.ne (show i+1 < P.parts.card by have := h.bound hb; omega)
  have := h.ord _ _ (show i < i+1 by omega) _ ha _ hx
  have := h.ord _ _ (show i+1 < j by omega) _ hx _ hb
  omega

def Consecutive (X Y : Finset (Fin n)) :=
  ∃ a ∈ X, ∃ b ∈ Y, (∀ x ∈ X, x ≤ a) ∧ (∀ y ∈ Y, b ≤ y) ∧ a.val + 1 = b.val

lemma Enum.cons (h : Enum P f) {i : ℕ} (hi : i+1 < P.parts.card) : Consecutive (f i) (f (i+1)) := by
  have h1 := h.ne (show i < P.parts.card by omega)
  have h2 := h.ne hi
  let a := (f i).max' h1
  let b := (f (i+1)).min' h2
  have ha : a ∈ f i := max'_mem .. 
  have hb : b ∈ f (i+1) := min'_mem .. 
  have lt := h.ord _ _ (Nat.lt_succ_self i) _ ha _ hb
  refine ⟨a,ha,b,hb,fun _ hx => le_max' _ _ hx,fun _ hy => min'_le _ _ hy,?_⟩
  let c : Fin n := ⟨a.val+1,by omega⟩
  have ac : a < c := Nat.lt_succ_self _
  obtain ⟨j,_,hj⟩ := h.all _ (P.part_mem.mpr (mem_univ c))
  have hc : c ∈ f j := hj.symm ▸ (P.mem_part_self.mpr (mem_univ c))
  rcases lt_trichotomy j i with l|l|l
  · exact (ac.asymm (h.ord _ _ l _ hc _ ha)).elim
  · subst j; exact (ac.not_ge (le_max' _ _ hc)).elim
  rcases eq_or_lt_of_le (show i+1 ≤ j from l) with e|e
  · subst j
    have : b ≤ c := min'_le _ _ hc
    exact le_antisymm lt this
  have : b < c := h.ord _ _ e _ hb _ hc
  exact (Nat.not_lt_of_le lt this).elim

end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm
namespace TGrid
variable {A : Type*} {n m : ℕ} {M : Matrix (Fin n) (Fin m) A}
  {R : Part n} {C : Part m} {f : ℕ → Finset (Fin n)} {g : ℕ → Finset (Fin m)}
  {k : ℕ}

lemma mixed_mono {U U' : Finset (Fin n)} {V V' : Finset (Fin m)}
    (h : IsMixed M U V) (hu : U ⊆ U') (hv : V ⊆ V') : IsMixed M U' V' :=
  ⟨fun a => h.1 (fun _ p _ q _ r => a _ (hu p) _ (hu q) _ (hv r)),
   fun a => h.2 (fun _ p _ q _ r => a _ (hu p) _ (hv q) _ (hv r))⟩

lemma mixed_ne {U : Finset (Fin n)} {V : Finset (Fin m)} (h : IsMixed M U V) :
    U.Nonempty ∧ V.Nonempty := by
  have hh := h.1
  unfold IsVertical at hh
  push Not at hh
  obtain ⟨i,hi,_,_,j,hj,_⟩ := hh
  exact ⟨⟨_,hi⟩,⟨_,hj⟩⟩

def marks (M : Matrix (Fin n) (Fin m) A) (f : ℕ → Finset (Fin n)) (g : ℕ → Finset (Fin m))
    (a : ℕ) : RelN := fun i j => IsMixed M (pair f (2*i)) (pair g (2*j+a))

lemma no_marks (hf : Enum R f) (hg : Enum C g) (a : ℕ) (h : MixedFree M (k+1)) :
    ¬ Grid (k+1) (k+1) (marks M f g a) := by
  rintro ⟨x,y,hxy,hx,hy⟩
  obtain ⟨r,hr,h1⟩ := envelope (Nat.succ_pos k) x (fun i => pair f (2*i))
    (fun i hi j hj => (mixed_ne (hxy i hi j hj)).1) (by
      intro i hi j hj u hu v hv iu
      have := hx i hi j hj u hu v hv iu
      exact hf.sep (by omega))
  obtain ⟨c,hc,h2⟩ := envelope (Nat.succ_pos k) (fun j i => y i j) (fun j => pair g (2*j+a))
    (fun j hj i hi => (mixed_ne (hxy i hi j hj)).2) (by
      intro j hj i hi v hv u hu jv
      have := hy i hi j hj u hu v hv jv
      exact hg.sep (by omega))
  exact h ⟨r,c,hr,hc,fun i j => mixed_mono (hxy i i.isLt j j.isLt) (h1 i j) (h2 j i)⟩

lemma pair_count (hg : Enum C g) (l : C.parts.card ≤ R.parts.card) (i : ℕ) :
    mixedValueCol M (pair f (2*i)) C ≤ 2 * (
      #(line (marks M f g 0) i (range R.parts.card)) +
      #(line (marks M f g 1) i (range R.parts.card))) := by
  let H (a : ℕ) := line (marks M f g a) i (range R.parts.card)
  let U := (H 0).image (fun j => g (2*j+0)) ∪ (H 1).image (fun j => g (2*j+1))
  have sz : U.card ≤ (H 0).card + (H 1).card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have aux (j : ℕ) (hj : j < C.parts.card) (hm : IsMixed M (pair f (2*i)) (pair g j)) :
      g j ∈ U := by
    have aux' (a : ℕ) (e : 2*(j/2)+a = j) : g j ∈ (H a).image (fun z => g (2*z+a)) := by
      apply mem_image.mpr
      refine ⟨j/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by rw [e]⟩
      unfold marks
      rwa [e]
    rcases show 2*(j/2)+0 = j ∨ 2*(j/2)+1 = j by omega with h|h
    · exact mem_union_left _ (aux' 0 h)
    exact mem_union_right _ (aux' 1 h)
  unfold mixedValueCol
  rw [two_mul (_ + _)]
  apply Nat.add_le_add
  · apply le_trans _ sz
    apply card_le_card
    intro Y hY
    obtain ⟨hp,hm⟩ := mem_filter.mp hY
    obtain ⟨j,hj,rfl⟩ := hg.all Y hp
    exact aux j hj (mixed_mono hm (Subset.refl _) subset_union_left)
  · apply le_trans _ sz
    apply card_le_card
    intro Y hY
    obtain ⟨hp,Z,hz,b,hb,c,hc,bm,_,bc,hm⟩ := mem_filter.mp hY
    obtain ⟨j,hj,rfl⟩ := hg.all Y hp
    obtain ⟨u,hu,rfl⟩ := hg.all Z hz
    have ne : g j ≠ g u := by
      intro e
      have := bm c (e.symm ▸ hc)
      omega
    have e := hg.next hb hc bc ne
    subst u
    apply aux j hj
    apply mixed_mono hm (Subset.refl _)
    exact insert_subset (mem_union_left _ hb) (singleton_subset_iff.mpr (mem_union_right _ hc))

lemma find_pair (hR : IsDivision R) (hC : IsDivision C) (l : C.parts.card ≤ R.parts.card)
    (hr : 1 < R.parts.card) (h : MixedFree M (k+1)) :
    ∃ X ∈ R.parts, ∃ Y ∈ R.parts, X ≠ Y ∧ Consecutive X Y ∧
        mixedValueCol M (X ∪ Y) C ≤ 12 * density k := by
  obtain ⟨f,hf⟩ := enumerate hR
  obtain ⟨g,hg⟩ := enumerate hC
  let N := R.parts.card
  let W (i : ℕ) := mixedValueCol M (pair f (2*i)) C
  have bound (a : ℕ) : ∑ i ∈ range N, #(line (marks M f g a) i (range N)) ≤ density k * N := by
    simpa only [total,mass,sum_boole,Nat.cast_id,line] using sparse k N (no_marks hf hg a h)
  have le : ∑ i ∈ range (N/2), W i ≤ 4 * density k * N := by
    refine (sum_le_sum_of_subset (range_mono (Nat.div_le_self N 2))).trans ?_
    refine (sum_le_sum (fun i _ => pair_count (M:=M) (f:=f) hg l i)).trans ?_
    rw [← mul_sum,sum_add_distrib]
    linarith [bound 0,bound 1]
  have small : ∃ i < N/2, W i ≤ 12 * density k := by
    by_contra! bad
    have h1 : N ≤ 3*(N/2) := by unfold N; omega
    have inc := sum_lt_sum_of_nonempty (s:=range (N/2))
      (nonempty_range_iff.mpr (by unfold N; omega)) (fun i hi => bad i (mem_range.mp hi))
    rw [sum_const,card_range,smul_eq_mul] at inc
    nlinarith [Nat.mul_le_mul_left (4*density k) h1]
  obtain ⟨i,hi,hw⟩ := small
  unfold N at hi
  have hm : 2*i+1 < R.parts.card := by omega
  refine ⟨_,hf.mem (2*i) (by omega),_,hf.mem (2*i+1) hm,?_,hf.cons hm,hw⟩
  intro e
  obtain ⟨x,hx⟩ := hf.ne hm
  exact lt_irrefl x (hf.ord _ _ (Nat.lt_succ_self (2*i)) x (e.symm ▸ hx) x hx)
end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid
-- mergeParts adapted from kmehltretter82's Prove2Me solution to lemma_5_2
-- submission 018e066a-d2a7-482a-9471-a78670b2079a (Apache-2.0).
def mergeParts {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) {X Y : Finset α} (hX : X ∈ P.parts) (hY : Y ∈ P.parts) (_hne : X ≠ Y) :
    Finpartition s where
  parts := insert (X ∪ Y) ((P.parts.erase X).erase Y)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [mem_coe, mem_insert, mem_erase] at hA hB
    have hdisj : ∀ {U V}, U ∈ P.parts → V ∈ P.parts → U ≠ V → Disjoint U V :=
      fun hU hV hUV => P.disjoint hU hV hUV
    change Disjoint A B
    rcases hA with rfl | ⟨hAY, hAX, hA_mem⟩
    · rcases hB with rfl | ⟨hBY, hBX, hB_mem⟩
      · exact False.elim (hAB rfl)
      · exact disjoint_sup_left.mpr ⟨hdisj hX hB_mem (Ne.symm hBX),
          hdisj hY hB_mem (Ne.symm hBY)⟩
    · rcases hB with rfl | ⟨_, _, hB_mem⟩
      · exact disjoint_sup_right.mpr ⟨hdisj hA_mem hX hAX, hdisj hA_mem hY hAY⟩
      · exact hdisj hA_mem hB_mem hAB
  sup_parts := by
    refine Eq.trans ?_ P.sup_parts
    ext a
    simp only [mem_sup, id_eq, mem_insert, mem_erase]
    constructor
    · rintro ⟨Z, rfl | ⟨_, _, hZ⟩, ha⟩
      · rcases mem_union.mp ha with haX | haY
        · exact ⟨X, hX, haX⟩
        · exact ⟨Y, hY, haY⟩
      · exact ⟨Z, hZ, ha⟩
    · rintro ⟨Z, hZ, ha⟩
      by_cases hZX : Z = X
      · rw [hZX] at ha
        exact ⟨X ∪ Y, Or.inl rfl, mem_union_left Y ha⟩
      · by_cases hZY : Z = Y
        · rw [hZY] at ha
          exact ⟨X ∪ Y, Or.inl rfl, mem_union_right X ha⟩
        · exact ⟨Z, Or.inr ⟨hZY, hZX, hZ⟩, ha⟩
  bot_notMem := by
    intro hmem
    simp only [bot_eq_empty, mem_insert, mem_erase] at hmem
    rcases hmem with heq | ⟨_, _, hZ⟩
    · rcases P.nonempty_of_mem_parts hX with ⟨x, hx⟩
      exact Nonempty.ne_empty ⟨x, mem_union_left Y hx⟩ heq.symm
    · exact P.ne_bot hZ rfl


lemma merged_lt {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (h : IsMergeStep P Q) : Q.parts.card < P.parts.card := by
  obtain ⟨X,hX,Y,hY,ne,he⟩ := h
  rw [he]
  have hmem := mem_erase.mpr ⟨ne.symm,hY⟩
  have c := card_insert_le (X ∪ Y) ((P.parts.erase X).erase Y)
  have d := card_lt_card (erase_ssubset hX)
  have e := card_lt_card (erase_ssubset hmem)
  omega

variable {A : Type*} {n m : ℕ} {M : Matrix (Fin n) (Fin m) A}
  {R : Part n} {C : Part m} {X Y : Finset (Fin n)} {d k : ℕ}

lemma itv_union (hX : IsIntervalSet X) (hY : IsIntervalSet Y) (h : Consecutive X Y) :
    IsIntervalSet (X ∪ Y) := by
  obtain ⟨a,ha,b,hb,hm,hn,e⟩ := h
  intro u hu v hv w uw wv
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact mem_union_left _ (hX _ hu _ hv w uw wv)
  · rcases le_or_gt w a with l|l
    · exact mem_union_left _ (hX _ hu _ ha w uw l)
    · exact mem_union_right _ (hY _ hb _ hv w (by omega) wv)
  · have := hm _ hv
    have := hn _ hu
    omega
  exact mem_union_right _ (hY _ hu _ hv w uw wv)

lemma div_merge (hR : IsDivision R) (hX : X ∈ R.parts) (hY : Y ∈ R.parts) (ne : X ≠ Y)
    (h : Consecutive X Y) : IsDivision (mergeParts R hX hY ne) := by
  intro Z hZ
  simp only [mergeParts,mem_insert,mem_erase] at hZ
  rcases hZ with rfl|⟨_,_,p⟩
  · exact itv_union (hR _ hX) (hR _ hY) h
  exact hR _ p

lemma trans_mixed (M : Matrix (Fin n) (Fin m) A) (U : Finset (Fin n)) (V : Finset (Fin m)) :
    IsMixed M.transpose V U ↔ IsMixed M U V := by
  unfold IsMixed IsHorizontal IsVertical
  simp only [Matrix.transpose_apply]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun h => b (fun j hj i hi u hu => h i hi u hu j hj),
      fun h => a (fun j hj v hv i hi => h i hi j hj v hv)⟩
  · rintro ⟨a,b⟩
    exact ⟨fun h => b (fun i hi j hj v hv => h j hj v hv i hi),
      fun h => a (fun i hi u hu j hj => h j hj i hi u hu)⟩

lemma trans_free (h : MixedFree M k) : MixedFree M.transpose k := by
  rintro ⟨r,c,hr,hc,p⟩
  exact h ⟨c,r,hc,hr,fun i j => (trans_mixed ..).mp (p j i)⟩

lemma trans_col (M : Matrix (Fin n) (Fin m) A) (R : Part n) (U : Finset (Fin m)) :
    mixedValueCol M.transpose U R = mixedValueRow M R U := by
  unfold mixedValueCol mixedValueRow
  congr 2 <;> ext <;> rw [mem_filter,mem_filter] <;> simp only [IsMixedCutRow,IsMixedCutCol,trans_mixed]

lemma trans_row (M : Matrix (Fin n) (Fin m) A) (C : Part m) (U : Finset (Fin n)) :
    mixedValueRow M.transpose C U = mixedValueCol M U C := by
  unfold mixedValueCol mixedValueRow
  congr 2 <;> ext <;> rw [mem_filter,mem_filter] <;> simp only [IsMixedCutRow,IsMixedCutCol,trans_mixed]

lemma trans_mv (h : MixedValueLE M R C d) : MixedValueLE M.transpose C R d := by
  simpa only [MixedValueLE,trans_col,trans_row] using And.intro h.2 h.1
    -- simplify the goal by transposition

lemma div_bot (n : ℕ) : IsDivision (⊥ : Part n) := by
  intro X h
  obtain ⟨x,_,rfl⟩ := Finpartition.mem_bot_iff.mp h
  intro a ha b hb c ac cb
  simp only [mem_singleton] at *
  omega

lemma bot_col (M : Matrix (Fin n) (Fin m) A) (C : Part m) (X : Finset (Fin n))
    (h : X ∈ (⊥ : Part n).parts) : mixedValueCol M X C = 0 := by
  obtain ⟨x,_,rfl⟩ := Finpartition.mem_bot_iff.mp h
  have hx (Y : Finset (Fin m)) : ¬ IsMixed M {x} Y := by
    intro a
    apply a.1
    simp [IsVertical]
  simp [mixedValueCol,IsMixedCutCol,hx]

lemma bot_mv (M : Matrix (Fin n) (Fin m) A) (d : ℕ) :
    MixedValueLE M ⊥ ⊥ d := by
  constructor
  · intro X h
    rw [← trans_col,bot_col _ _ _ h]
    exact Nat.zero_le _
  intro X h
  rw [bot_col _ _ _ h]
  exact Nat.zero_le _

end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid

def Chain {α : Type*} (good endp : α → Prop) (step : α → α → Prop) (a : α) :=
  ∃ (N : ℕ) (u : Fin (N+1) → α), u 0 = a ∧ endp (u (Fin.last N)) ∧
    (∀ i : Fin N, step (u i.castSucc) (u i.succ)) ∧ ∀ i, good (u i)

lemma budget (k : ℕ) : 12 * density k ≤ ⌊2 * cMT (k+1)⌋₊ := by
  apply Nat.le_floor
  push_cast
  linarith [density_lt k,Nat.cast_nonneg (α:=ℝ) (density k)]

end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid
variable {A : Type*} {n m : ℕ} {M : Matrix (Fin n) (Fin m) A} {R R' : Part n} {C C' : Part m}
  {d a : ℕ}

def agrees (M : Matrix (Fin n) (Fin m) A) (R : Part n) (C : Part m) : Setoid (Fin n) where
  r i j := R.part i = R.part j ∧
    ∀ y, ¬ IsMixed M (R.part i) (C.part y) → M i y = M j y
  iseqv := by
    refine ⟨fun _ => ⟨rfl,fun _ _ => rfl⟩,?_,?_⟩
    · rintro i j ⟨e,h⟩
      exact ⟨e.symm,fun y hy => (h y (e.symm ▸ hy)).symm⟩
    rintro i j k ⟨e,h⟩ ⟨f,g⟩
    exact ⟨e.trans f,fun y hy => (h y hy).trans (g y (e ▸ hy))⟩

def fine (M : Matrix (Fin n) (Fin m) A) (R : Part n) (C : Part m) : Part n :=
  Finpartition.ofSetoid (agrees M R C)

lemma same {i j : Fin n} :
    (fine M R C).part i = (fine M R C).part j ↔ R.part i = R.part j ∧
    ∀ y, ¬ IsMixed M (R.part i) (C.part y) → M i y = M j y := by
  rw [eq_comm,← (fine M R C).mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)]
  exact Finpartition.mem_part_ofSetoid_iff_rel

lemma le_of_parts {P Q : Part n} (h : ∀ i j, P.part i = P.part j → Q.part i = Q.part j) :
    P ≤ Q := by
  intro X hx
  obtain ⟨i,hi⟩ := P.nonempty_of_mem_parts hx
  refine ⟨Q.part i,Q.part_mem.mpr (mem_univ i),fun j hj => ?_⟩
  exact (Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mpr (h j i
    ((P.part_eq_of_mem hx hj).trans (P.part_eq_of_mem hx hi).symm))

lemma subset_part {P Q : Part n} (h : P ≤ Q) (i : Fin n) : P.part i ⊆ Q.part i := by
  obtain ⟨X,hX,u⟩ := h (P.part_mem.mpr (mem_univ i))
  rw [Q.part_eq_of_mem hX (u (P.mem_part_self.mpr (mem_univ _)))]
  exact u

lemma below : fine M R C ≤ R := le_of_parts (fun _ _ h => (same.mp h).1)

lemma fine_mono (hr : R ≤ R') (hc : C ≤ C') : fine M R C ≤ fine M R' C' := by
  apply le_of_parts
  intro i j e
  obtain ⟨eq,agree⟩ := same.mp e
  apply same.mpr
  refine ⟨?_,fun y hy => agree _ (fun m => hy (mixed_mono m (subset_part hr i) (subset_part hc y)))⟩
  exact (R'.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mp
    (subset_part hr j ((R.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mpr eq))

def Cap (P Q : Part n) (a : ℕ) := ∀ X ∈ Q.parts, (X.image P.part).card ≤ a

lemma img_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ i ∈ s, ∀ j ∈ s, g i = g j → f i = f j) :
    (s.image f).card ≤ (s.image g).card := by
  by_cases e : s.Nonempty
  · let l (y : γ) := if hy : y ∈ s.image g then (mem_image.mp hy).choose else e.choose
    refine le_trans (b:=((s.image g).image (fun y => f (l y))).card) (card_le_card ?_) card_image_le
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have hg := mem_image_of_mem g hi
    refine mem_image.mpr ⟨g i,hg,?_⟩
    unfold l
    rw [dif_pos hg]
    exact h _ (mem_image.mp hg).choose_spec.1 _ hi (mem_image.mp hg).choose_spec.2
  simp [not_nonempty_iff_eq_empty.mp e]

lemma fine_cap [Fintype A] (hm : 1 ≤ m) (hr : IsDivision R) (hc : IsDivision C)
    (hv : MixedValueLE M R C d) : Cap (fine M R C) R (Fintype.card A ^ (d+1)) := by
  intro X hX
  refine le_trans ?_ (row_types_le hm M R C hr hc d hv X hX)
  apply img_le
  intro i hi j hj h
  apply same.mpr
  rw [R.part_eq_of_mem hX hi,R.part_eq_of_mem hX hj]
  exact ⟨rfl,fun y hy => congrFun h ⟨y,hy⟩⟩

lemma change_le (h : IsMergeStep R R' ∨ R' = R) : R ≤ R' := by
  rcases h with ⟨X,hX,Y,hY,_,he⟩|rfl
  · intro Z hz
    rw [he]
    by_cases zx : Z = X
    · exact ⟨_,mem_insert_self ..,zx ▸ subset_union_left⟩
    by_cases zy : Z = Y
    · exact ⟨_,mem_insert_self ..,zy ▸ subset_union_right⟩
    exact ⟨Z,mem_insert_of_mem (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩),Subset.refl _⟩
  exact le_rfl

lemma change_cap {P : Part n} (ha : Cap P R a) (h : IsMergeStep R R' ∨ R' = R) :
    Cap P R' (2*a) := by
  intro Z hz
  rw [two_mul]
  rcases h with ⟨X,hX,Y,hY,_,he⟩|rfl
  · rw [he,mem_insert] at hz
    rcases hz with rfl|h
    · rw [image_union]
      exact (card_union_le ..).trans (Nat.add_le_add (ha _ hX) (ha _ hY))
    exact (ha Z (mem_erase.mp (mem_erase.mp h).2).2).trans (Nat.le_add_right ..)
  exact (ha Z hz).trans (Nat.le_add_right ..)

lemma cap_refines {P Q S : Part n} (hp : P ≤ Q) (hq : Q ≤ S) (hc : Cap P S a) :
    KRefines a P Q := by
  refine ⟨hp,?_⟩
  intro Y hy
  obtain ⟨Z,hz,l⟩ := hq hy
  apply le_trans _ (hc _ hz)
  apply card_le_card
  intro X hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  obtain ⟨x,mx⟩ := P.nonempty_of_mem_parts u
  exact mem_image.mpr ⟨_,l (v mx),P.part_eq_of_mem u mx⟩


end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid
variable {A : Type*} {n m : ℕ} {M : Matrix (Fin n) (Fin m) A} {R R' : Part n} {C C' : Part m}
  {d a : ℕ}

lemma coarsen {P Q : Part n} (cap : Cap P Q a) (S : Finset (Finset (Fin n))) (hs : S ⊆ Q.parts)
    (T : Finset (Finset (Fin n))) (ht : T ⊆ P.parts)
    (h : ∀ X ∈ T, ∃ Y ∈ S, X ⊆ Y) : T.card ≤ S.card*a := by
  let F (Y : Finset (Fin n)) := Y.image P.part
  have l : T ⊆ S.biUnion F := by
    intro X hx
    obtain ⟨Y,hy,xy⟩ := h _ hx
    obtain ⟨x,hx'⟩ := P.nonempty_of_mem_parts (ht hx)
    exact mem_biUnion.mpr ⟨_,hy,mem_image.mpr ⟨_,xy hx',P.part_eq_of_mem (ht hx) hx'⟩⟩
  exact (card_le_card l).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul S (fun y => (F y).card) a (fun Y hy => cap _ (hs hy))).trans (by rw [smul_eq_mul])))

lemma top_small (n : ℕ) : (⊤ : Part n).parts.card ≤ 1 := by
  exact card_le_one.mpr (fun _ hx _ hy => Finpartition.parts_top_subsingleton _ hx hy)

end TGrid

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid
variable {A : Type*} [Fintype A] {n m : ℕ} {M : Matrix (Fin n) (Fin m) A}
  {d a : ℕ}

lemma pos_c (t : ℕ) : 1 ≤ 2 * cMT t := by
  have ht : 1 ≤ ((t:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have hu : 1 ≤ (2:ℝ)^(4*t) := one_le_pow₀ (by norm_num)
  unfold cMT
  nlinarith [one_le_mul_of_one_le_of_one_le ht hu]

lemma num (b t : ℕ) (hb : 1 ≤ b) (hd : d = ⌊2*cMT t⌋₊) (ha : a = b ^ (d+1)) :
    2*a * (d*a) ≤ ⌊4 * cMT t * (b:ℝ) ^ (4 * cMT t + 2)⌋₊ := by
  have p := pos_c t
  have l : (d:ℝ) ≤ 2*cMT t := hd.symm ▸ Nat.floor_le (by linarith)
  apply Nat.le_floor
  rw [ha,show 2*b^(d+1)*(d*b^(d+1)) = 2*d*b^((d+1)+(d+1)) by rw [pow_add]; ring]
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb)
  push_cast
  linarith

end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid

variable {A : Type*} {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
  {R R' P Q : Part n} {k a d : ℕ}

lemma cap_mono (l : P ≤ Q) (h : Cap P R a) : Cap Q R a := by
  intro X hx
  refine le_trans ?_ (h X hx)
  apply img_le
  intro i _ j _ e
  exact (Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mp
    (subset_part l j ((P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).mpr e))

lemma intermediate (l : P < Q) : ∃ P', IsMergeStep P P' ∧ P' ≤ Q := by
  have bad : ¬ ∀ i j, Q.part i = Q.part j → P.part i = P.part j :=
    fun h => l.not_ge (le_of_parts h)
  push Not at bad
  obtain ⟨i,j,eq,ne⟩ := bad
  have hi := P.part_mem.mpr (mem_univ i)
  have hj := P.part_mem.mpr (mem_univ j)
  refine ⟨mergeParts P hi hj ne,⟨_,hi,_,hj,ne,rfl⟩,?_⟩
  intro Z hz
  simp only [mergeParts,mem_insert,mem_erase] at hz
  rcases hz with rfl|⟨_,_,h⟩
  · exact ⟨_,Q.part_mem.mpr (mem_univ i),
      union_subset (subset_part l.le i) (by rw [eq]; exact subset_part l.le j)⟩
  exact l.le h

def ok (M : Matrix (Fin n) (Fin n) A) (d : ℕ) (P : Part n) : Prop := ErrorLE M P P d
def Can (M : Matrix (Fin n) (Fin n) A) (d : ℕ) (P : Part n) :=
  Chain (ok M d) (fun Q => Q.parts.card ≤ 1) IsMergeStep P

lemma enter (h : ok M d P) (hs : IsMergeStep P Q) (hc : Can M d Q) : Can M d P := by
  obtain ⟨N,u,rfl,he,hst,hg⟩ := hc
  let v : Fin (N+1+1) → Part n := Fin.cons P u
  have v0 : v 0 = P := Fin.cons_zero ..
  have vs (i : Fin (N+1)) : v i.succ = u i := Fin.cons_succ ..
  refine ⟨N+1,v,v0,?_,?_,?_⟩
  · rw [← Fin.succ_last,vs]
    exact he
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.castSucc_zero,v0,vs] using hs
    | succ j =>
      rw [← Fin.succ_castSucc,vs,vs]
      exact hst j
  · intro i
    cases i using Fin.cases with
    | zero => rwa [v0]
    | succ j => rw [vs]; exact hg j

lemma bridge (cap : Cap P R a) (l : P ≤ Q) (hc : Can M d Q)
    (h : ∀ S, S ≤ Q → Cap S R a → ok M d S) : Can M d P := by
  induction P using WellFounded.induction (measure (fun S : Part n => S.parts.card)).wf with
  | h P ih =>
    rcases l.eq_or_lt with e|lt
    · rwa [e]
    obtain ⟨P',hs,hq⟩ := intermediate lt
    exact enter (h P lt.le cap) hs (ih P' (merged_lt hs)
      (cap_mono (change_le (.inl hs)) cap) hq)

lemma ok_small (l : P.parts.card ≤ d) : ok M d P :=
  ⟨fun _ _ => (card_filter_le ..).trans l,fun _ _ => (card_filter_le ..).trans l⟩

lemma sym_error (sym : M.transpose = M) (hv : MixedValueLE M R R d)
    (l : P ≤ fine M R R) (cap : Cap P R a) : ok M (d*a) P := by
  have b (X) (hx : X ∈ P.parts) : #{Y ∈ P.parts | ¬ ZoneConst M X Y} ≤ d*a := by
    obtain ⟨U,hu,xu⟩ := (l.trans below) hx
    let S := R.parts.filter (fun V => IsMixed M U V)
    have sz : S.card ≤ d := (Nat.le_add_right _ _).trans (hv.2 U hu)
    refine le_trans (coarsen cap S (filter_subset ..) _ (filter_subset ..) ?_) (Nat.mul_le_mul_right _ sz)
    intro Y hy
    obtain ⟨hp,hb⟩ := mem_filter.mp hy
    obtain ⟨V,hv,yv⟩ := (l.trans below) hp
    refine ⟨V,mem_filter.mpr ⟨hv,?_⟩,yv⟩
    by_contra h
    apply hb
    intro i hi i' hi' j hj j' hj'
    obtain ⟨Z,hz,xz⟩ := l hx
    obtain ⟨W,hw,yw⟩ := l hp
    have e := same.mp (((fine M R R).part_eq_of_mem hz (xz hi)).trans
      ((fine M R R).part_eq_of_mem hz (xz hi')).symm)
    have f := same.mp (((fine M R R).part_eq_of_mem hw (yw hj)).trans
      ((fine M R R).part_eq_of_mem hw (yw hj')).symm)
    have c := f.2 i' (by rw [R.part_eq_of_mem hv (yv hj),R.part_eq_of_mem hu (xu hi')]
                         intro hm; exact h ((trans_mixed ..).mp (by rwa [sym])))
    have s (x y) : M x y = M y x := congrFun (congrFun sym y) x
    exact (e.2 j (by rwa [R.part_eq_of_mem hu (xu hi),R.part_eq_of_mem hv (yv hj)])).trans
      ((s _ _).trans (c.trans (s _ _)))
  refine ⟨b,fun X hx => le_trans (card_le_card ?_) (b X hx)⟩
  intro Y hy
  obtain ⟨hp,hb⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  refine ⟨hp,fun hh => hb ?_⟩
  intro i hi i' hi' j hj j' hj'
  change M.transpose j i = M.transpose j' i'
  rw [sym]
  exact hh j hj j' hj' i hi i' hi'
end TGrid
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth
namespace TGrid

variable {A : Type*} [Fintype A] {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
  {R R' P Q : Part n} {k a d : ℕ}

lemma diag_pick (sym : M.transpose = M) (h : MixedFree M (k+1)) (hd : 12*density k ≤ d)
    (hr : IsDivision R) (hv : MixedValueLE M R R d) (l : 1 < R.parts.card) :
    ∃ S, IsMergeStep R S ∧ IsDivision S ∧ MixedValueLE M S S d := by
  obtain ⟨X,hX,Y,hY,ne,cons,v⟩ := find_pair hr hr le_rfl l h
  let S := mergeParts R hX hY ne
  have hs := div_merge hr hX hY ne cons
  have f (U) (hu : U ∈ S.parts) : mixedValueRow M S U ≤ d := by
    apply (lemma_5_6 M R S hr U (hs _ hu) X Y hX hY cons rfl).trans
    rw [← trans_col,sym]
    simp only [S,mergeParts,mem_insert,mem_erase] at hu
    rcases hu with rfl|⟨_,_,p⟩
    · exact v.trans hd
    exact hv.2 _ p
  refine ⟨S,⟨X,hX,Y,hY,ne,rfl⟩,hs,f,?_⟩
  intro U hu
  rw [← trans_row,sym]
  exact f U hu

lemma diag_can (sym : M.transpose = M) (h : MixedFree M (k+1)) (hd : 12*density k ≤ d)
    (hn : 1 ≤ n) (pd : 1 ≤ d) (ha : a = Fintype.card A ^ (d+1))
    (hr : IsDivision R) (hv : MixedValueLE M R R d)
    (lp : P ≤ fine M R R) (cap : Cap P R (2*a)) : Can M (d*(2*a)) P := by
  induction R using WellFounded.induction (measure (fun S : Part n => S.parts.card)).wf generalizing P with
  | h R ih =>
    by_cases l : 1 < R.parts.card
    · obtain ⟨S,hs,div,mv⟩ := diag_pick sym h hd hr hv l
      have lt := change_le (.inl hs)
      have ca : Cap (fine M R R) R a := by
        rw [ha]
        exact fine_cap hn hr hr hv
      have later := ih S (merged_lt hs) div mv (fine_mono lt lt) (change_cap ca (.inl hs))
      exact bridge cap lp later (fun _ => sym_error sym hv)
    have ub : 2*a ≤ d*(2*a) := Nat.le_mul_of_pos_left _ pd
    have pa : 1 ≤ 2*a := by
      let : Nonempty A := ⟨M ⟨0,hn⟩ ⟨0,hn⟩⟩
      rw [ha]
      exact one_le_mul_of_one_le_of_one_le (by decide) (Nat.one_le_pow _ _ Fintype.card_pos)
    have done : Can M (d*(2*a)) ⊤ :=
      ⟨0,fun _ => ⊤,rfl,top_small _,fun i => Fin.elim0 i,fun _ =>
        ok_small ((top_small _).trans (pa.trans ub))⟩
    refine bridge cap le_top done ?_
    intro S _ hc
    apply ok_small
    have lu : S ≤ R := by
      intro Z hz
      obtain ⟨i,hi⟩ := S.nonempty_of_mem_parts hz
      refine ⟨_,R.part_mem.mpr (mem_univ i),?_⟩
      intro j _
      have e := card_le_one.mp (show R.parts.card ≤ 1 by omega)
        _ (R.part_mem.mpr (mem_univ i)) _ (R.part_mem.mpr (mem_univ j))
      rw [e]
      exact R.mem_part_self.mpr (mem_univ _)
    exact (coarsen hc R.parts (Subset.refl _) S.parts (Subset.refl _) (fun _ hz => lu hz)).trans
      (Nat.mul_le_mul_right _ (by omega))
end TGrid

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Classical TwinWidthI.GridThm TwinWidthI.BoolWidth TwinWidthI.MinorFree
namespace TGrid
variable {V : Type} [Fintype V] [DecidableEq V] {n d : ℕ} {R R' : Part n}

def ren (σ : V ≃ Fin n) : Finset (Fin n) ≃o Finset V where
  toEquiv := σ.symm.finsetCongr
  map_rel_iff' := map_subset_map

def pull (σ : V ≃ Fin n) (R : Part n) : Finpartition (univ : Finset V) :=
  (R.map (ren σ)).copy (map_univ_equiv σ.symm)

lemma pull_parts (σ : V ≃ Fin n) (R : Part n) :
    (pull σ R).parts = R.parts.map σ.symm.finsetCongr.toEmbedding := rfl

lemma pull_bot (σ : V ≃ Fin n) : pull σ ⊥ = ⊥ := by
  apply Finpartition.ext
  rw [pull_parts]
  ext X
  rw [mem_map_equiv,Finpartition.mem_bot_iff,Finpartition.mem_bot_iff]
  constructor
  · rintro ⟨i,_,e⟩
    refine ⟨σ.symm i,mem_univ _,?_⟩
    have he := σ.symm.finsetCongr.eq_symm_apply.mp e
    simpa only [Equiv.finsetCongr_apply,map_singleton,Equiv.toEmbedding_apply] using he
  rintro ⟨v,_,rfl⟩
  exact ⟨σ v,mem_univ _,by simp⟩

lemma pull_merge (σ : V ≃ Fin n) (h : IsMergeStep R R') :
    IsMergeStep (pull σ R) (pull σ R') := by
  obtain ⟨X,hX,Y,hY,ne,he⟩ := h
  unfold IsMergeStep
  rw [pull_parts,pull_parts,he,map_insert,map_erase,map_erase]
  exact ⟨_,mem_map_of_mem _ hX,_,mem_map_of_mem _ hY,σ.symm.finsetCongr.injective.ne ne,
    by simp only [Equiv.toEmbedding_apply,Equiv.finsetCongr_apply,map_union]⟩

lemma pull_ok (G : SimpleGraph V) (σ : V ≃ Fin n) (h : ok (adjMat G σ) d R) :
    IsDPartition G (pull σ R) d := by
  intro X hx
  rw [pull_parts] at hx ⊢
  obtain ⟨U,hu,rfl⟩ := mem_map.mp hx
  refine le_trans ?_ (h.1 U hu)
  rw [← card_map (f:=σ.symm.finsetCongr.toEmbedding)]
  apply card_le_card
  intro Y hy
  obtain ⟨p,_,b⟩ := mem_filter.mp hy
  obtain ⟨W,hw,rfl⟩ := mem_map.mp p
  apply mem_map_of_mem
  refine mem_filter.mpr ⟨hw,?_⟩
  intro c
  apply b
  obtain ⟨u,mu⟩ := R.nonempty_of_mem_parts hu
  obtain ⟨w,mw⟩ := R.nonempty_of_mem_parts hw
  have a (x : V) (hx : x ∈ σ.symm.finsetCongr U) (y : V) (hy : y ∈ σ.symm.finsetCongr W) :
      G.Adj x y ↔ G.Adj (σ.symm u) (σ.symm w) := by
    rw [Equiv.finsetCongr_apply,mem_map_equiv] at hx hy
    have l := c _ hx u mu _ hy w mw
    simpa [adjMat] using l
  by_cases e : G.Adj (σ.symm u) (σ.symm w)
  · exact Or.inl (fun x hx y hy => (a x hx y hy).mpr e)
  exact Or.inr (fun x hx y hy => _root_.mt (a x hx y hy).mp e)

lemma graphic (G : SimpleGraph V) (σ : V ≃ Fin n) (h : Can (adjMat G σ) d ⊥) {d' : ℕ}
    (l : d ≤ d') : TwinWidthLE G d' := by
  obtain ⟨N,u,h0,he,hs,hg⟩ := h
  refine ⟨N,fun i => pull σ (u i),by simp only [h0,pull_bot],?_,
    fun i => pull_merge σ (hs i),fun i X hx => (pull_ok G σ (hg i) _ hx).trans l⟩
  rw [pull_parts,card_map]
  exact he

lemma graph_bound (G : SimpleGraph V) (σ : V ≃ Fin n) (k : ℕ) (hk : 1 ≤ k)
    (h : MixedFree (adjMat G σ) k) :
    TwinWidthLE G ⌊4 * cMT k * (2 : ℝ) ^ (4 * cMT k + 2)⌋₊ := by
  cases k with
  | zero => omega
  | succ k =>
    let d := ⌊2 * cMT (k+1)⌋₊
    let a := 2^(d+1)
    let M := adjMat G σ
    have hs : M.transpose = M := by
      ext i j
      simp only [M,Matrix.transpose_apply,adjMat]
      exact decide_eq_decide.mpr (G.adj_comm _ _)
    have pd : 1 ≤ d := Nat.le_floor (by simpa using pos_c (k+1))
    have pa : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
    have p2 : 1 ≤ 2*a := one_le_mul_of_one_le_of_one_le (by decide) pa
    have aux : Can M (d*(2*a)) ⊥ := by
      by_cases hn : 1 ≤ n
      · refine diag_can hs h (budget k) hn pd (show a = Fintype.card Bool ^ (d+1) by simp [a])
          (div_bot n) (bot_mv M d) bot_le ?_
        intro X hx
        obtain ⟨x,_,rfl⟩ := Finpartition.mem_bot_iff.mp hx
        simpa using p2
      have l : (⊥ : Part n).parts.card = 0 := by simp [show n = 0 by omega]
      exact ⟨0,fun _ => ⊥,rfl,by simp; omega,fun i => Fin.elim0 i,fun _ => ok_small (by rw [l]; omega)⟩
    apply graphic G σ aux
    have l := num 2 (k+1) (by decide) (rfl : d = _) (rfl : a = _)
    norm_num only [Nat.cast_ofNat] at l
    exact le_trans (by nlinarith [Nat.mul_le_mul_left (2*d*a) pa]) l
end TGrid
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (σ : V ≃ Fin n) (k : ℕ) (hk : 1 ≤ k)
    (hM : TwinWidthI.GridThm.MixedFree (adjMat G σ) k) :
    TwinWidthI.BoolWidth.TwinWidthLE G ⌊4 * TwinWidthI.GridThm.cMT k * (2 : ℝ) ^ (4 * TwinWidthI.GridThm.cMT k + 2)⌋₊ := TGrid.graph_bound G σ k hk hM
