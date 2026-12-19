-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.theorem_23
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T07:35:04.307193+00:00
-- url     : https://prove2.me/submissions/8e5394fe-fd44-4e01-9247-7b50dd1377bf

import Definitions.hex_69.hex_56.Def_PolynomialSampling137_OneThird_AffineCubes
import Definitions.hex_be.hex_29.Def_PolynomialSampling137_OneThird_Supplement_Circuits

noncomputable section
open PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset
namespace Elim88
abbrev B := ZMod 2
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

structure Mask (f : X → ℝ) : Prop where
  val : ∀ x, f x ≠ 0 → f x = 1 ∨ f x = -1
  tri : ∀ x y z, f x ≠ 0 → f y ≠ 0 → f z ≠ 0 →
    f (x+y+z) = f x * f y * f z

def Aff (g : X → Y) := ∀ x y z, g (x+y+z) = g x + g y + g z

lemma pull {f : Y → ℝ} (h : Mask f) {g : X → Y} (hg : Aff g) : Mask (fun x => f (g x)) :=
  ⟨fun x => h.val _, fun x y z hx hy hz => by rw [hg, h.tri _ _ _ hx hy hz]⟩

lemma cut {f : X → ℝ} (h : Mask f) {P : X → Prop} [DecidablePred P]
    (hP : ∀ x y z, P x → P y → P z → P (x+y+z)) :
    Mask (fun x => if P x then f x else 0) := by
  constructor
  · intro x hx
    split_ifs at * with he
    · exact h.val x hx
    · contradiction
  · intro x y z hx hy hz
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hx hy hz
    rw [if_pos hx.1, if_pos hy.1, if_pos hz.1, if_pos (hP _ _ _ hx.1 hy.1 hz.1)]
    exact h.tri _ _ _ hx.2 hy.2 hz.2

lemma two (x : B) : x+x=0 := by revert x; decide
lemma casesB (x : B) : x=0 ∨ x=1 := by revert x; decide

lemma difference (f : X × B → ℝ) (hf : Mask f) (hc : ∀ x : X, x+x=0) :
    ∃ (d : ℕ) (g : X → ℝ), Mask g ∧ ∀ x, f (x,1) - f (x,0) = 2^d * g x := by
  classical
  by_cases he : ∃ x, f (x,0) ≠ 0 ∧ f (x,1) ≠ 0
  · obtain ⟨x,h0,h1⟩ := he
    have flip (b : B) (y : X) (hy : f (y,b) ≠ 0) :
        f (y,b+1) = f (x,0) * f (x,1) * f (y,b) := by
      simpa [Prod.mk_add_mk, hc, add_comm (1:B)] using hf.tri _ _ _ h0 h1 hy
    have eq (y : X) : f (y,1) = f (x,0) * f (x,1) * f (y,0) := by
      by_cases h : f (y,0) = 0
      · rw [h,mul_zero]
        by_contra hy
        have H := flip 1 y hy
        rw [two,h] at H
        exact (mul_ne_zero (mul_ne_zero h0 h1) hy) H.symm
      · simpa using flip 0 y h
    by_cases h : f (x,0) * f (x,1) = 1
    · refine ⟨0,fun _ => 0, ⟨by simp, by simp⟩,fun y => ?_⟩
      rw [eq y,h]; ring
    · have hn : f (x,0) * f (x,1) = -1 := by
        rcases hf.val _ h0 with h'|h' <;> rcases hf.val _ h1 with h''|h'' <;> rw [h',h''] at h ⊢ <;> norm_num at *
      refine ⟨1,fun y => f (y,1),pull hf (g:=fun y => (y,1)) ?_,fun y => ?_⟩
      · intro a b c; simp [Prod.mk_add_mk, two]
      · dsimp only; rw [eq y,hn]; ring
  · push Not at he
    let g := fun x => f (x,1) - f (x,0)
    have rep (x : X) (hx : g x ≠ 0) : ∃ b : B, f (x,b) ≠ 0 := by
      by_cases h : f (x,0) = 0
      · exact ⟨1,by simpa [g,h] using hx⟩
      · exact ⟨0,h⟩
    let sign := fun b : B => if b = 0 then (-1:ℝ) else 1
    have rel (x : X) (b : B) (hb : f (x,b) ≠ 0) : g x = sign b * f (x,b) := by
      rcases casesB b with rfl|rfl
      · simp [g,sign,he x hb]
      · have h : f (x,0) = 0 := by by_contra h; exact hb (he x h)
        simp [g,sign,h]
    refine ⟨0,g,?_,by simp [g]⟩
    constructor
    · intro x hx
      obtain ⟨b,hb⟩ := rep x hx
      rw [rel x b hb]
      rcases hf.val _ hb with h|h <;> rw [h] <;> unfold sign <;> split <;> norm_num
    · intro x y z hx hy hz
      obtain ⟨a,ha⟩ := rep x hx
      obtain ⟨b,hb⟩ := rep y hy
      obtain ⟨c,hc'⟩ := rep z hz
      have ht := hf.tri _ _ _ ha hb hc'
      simp only [Prod.mk_add_mk] at ht
      have hn : f (x+y+z,a+b+c) ≠ 0 := ht.symm ▸ mul_ne_zero (mul_ne_zero ha hb) hc'
      have hs : sign (a+b+c) = sign a * sign b * sign c := by
        rcases casesB a with rfl|rfl <;> rcases casesB b with rfl|rfl <;>
          rcases casesB c with rfl|rfl <;> simp only [zero_add,add_zero,two] <;> norm_num [sign]
      rw [rel _ _ hn,ht,hs,rel _ _ ha,rel _ _ hb,rel _ _ hc']
      ring

lemma scale {m : ℕ} {x : ℝ} (h : SignedDyadic m x) (d : ℤ) :
    SignedDyadic m (2^d * x) := by
  obtain ⟨l,σ,j,hl,hs,rfl⟩ := h
  refine ⟨l,σ,fun i => d + j i,hl,hs,?_⟩
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

lemma plus {m : ℕ} {x y : ℝ} (hx : SignedDyadic m x) (hy : SignedDyadic m y) :
    SignedDyadic (m+m) (x+y) := by
  obtain ⟨l,σ,j,hl,hs,rfl⟩ := hx
  obtain ⟨k,τ,p,hk,ht,rfl⟩ := hy
  refine ⟨l+k,Fin.append σ τ,Fin.append j p,by omega,?_,?_⟩
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using hs a
    · simpa using ht b
  · rw [Fin.sum_univ_add]
    simp

variable {s : ℕ}
lemma twice (x : Word s) : x+x=0 := by ext i; exact two _
lemma base {f : Word s → ℝ} (h : Mask f) : SignedDyadic 1 (∑ x, f x) := by
  classical
  by_cases hz : ∑ x, f x = 0
  · exact ⟨0,fun _ => 1, fun _ => 0,by decide,fun _ => Or.inl rfl,by simp [hz]⟩
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hz
  have he (b) (hb : f b ≠ 0) : f b = f a := by
    have ht (x) : f (a+b+x) = f a * f b * f x := by
      by_cases hx : f x = 0
      · rw [hx,mul_zero]
        by_contra hy
        have e := h.tri _ _ _ ha hb hy
        rw [← add_assoc,twice,zero_add,hx] at e
        exact (mul_ne_zero (mul_ne_zero ha hb) hy) e.symm
      · exact h.tri _ _ _ ha hb hx
    have hh := Fintype.sum_equiv (Equiv.addLeft (a+b)) (fun x => f a * f b * f x) f
      (fun x => (ht x).symm)
    rw [← mul_sum] at hh
    have hp := mul_right_cancel₀ hz (hh.trans (one_mul _).symm)
    rcases h.val a ha with e|e <;> rw [e] at hp ⊢ <;> linarith
  let H : AddSubgroup (Word s) := {
    carrier := {x | f (a+x) ≠ 0}
    zero_mem' := by simpa
    neg_mem' := by
      intro x hx
      rw [neg_eq_of_add_eq_zero_left (twice x)]
      exact hx
    add_mem' := by
      intro x y hx hy
      change f (a+(x+y)) ≠ 0
      have ht := h.tri _ _ _ ha (show f (a+x) ≠ 0 from hx) (show f (a+y) ≠ 0 from hy)
      rw [← add_assoc a a x,twice,zero_add,← add_assoc x a y,add_comm x a,add_assoc] at ht
      exact ht.symm ▸ mul_ne_zero (mul_ne_zero ha hx) hy }
  have hd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hsum : ∑ x, f x = (2:ℝ)^k * f a := by
    have hm : ∑ x, f x = ∑ x : Word s, if x ∈ H then f a else 0 := by
      symm
      apply Fintype.sum_equiv (Equiv.addLeft a)
      intro x
      change (if x ∈ H then f a else 0) = f (a+x)
      split
      · rename_i hmem; exact (he _ hmem).symm
      · rename_i hmem; exact (not_ne_iff.mp hmem).symm
    rw [hm,← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype]
    change (Fintype.card H : ℝ) * _ = _
    rw [hk]; norm_cast
  obtain ⟨c,hc,ec⟩ : ∃ c : ℤ, (c=1 ∨ c = -1) ∧ f a = c := by
    rcases h.val _ ha with ha'|ha'
    · exact ⟨1,Or.inl rfl,by simpa⟩
    · exact ⟨-1,Or.inr rfl,by simpa⟩
  exact ⟨1,fun _ => c,fun _ => k,le_rfl,fun _ => hc,by simp [hsum,ec,mul_comm]⟩

abbrev D (s : ℕ) := Word s × (ℕ → B)
variable {u : ℕ}
def Good (v : Word u → D s) (n : ℕ) :=
  ∀ f : D s → ℝ, Mask f → SignedDyadic (2^n) (∑ x, f (v x))

def put (i : ℕ) (x : D s) (b : B) : D s :=
  (x.1,fun j => if j = i then b else x.2 j)
lemma putAff (i : ℕ) {g : D s → B} (hg : Aff g) : Aff (fun x => put i x (g x)) := by
  intro x y z
  apply Prod.ext
  · rfl
  · funext j; by_cases hj : j = i <;> simp [put,hj,hg x y z]

lemma skip {v : Word u → D s} {n : ℕ} (hv : Good v n) (i : ℕ)
    {g : D s → B} (hg : Aff g) : Good (fun x => put i (v x) (g (v x))) n :=
  fun _ hf => hv _ (pull hf (putAff i hg))

lemma step {v : Word u → D s} {n : ℕ} (hv : Good v n) (i : ℕ)
    (b : B) (g : D s → B)
    (hg : ∀ x y z, g x = 1 → g y = 1 → g z = 1 → g (x+y+z) = 1) :
    Good (fun x => put i (v x) (b + g (v x))) (n+1) := by
  intro f hf
  let F := fun p : D s × B => f (put i p.1 (b+p.2))
  have hF : Mask F := by
    apply pull hf (g:=fun p : D s × B => put i p.1 (b+p.2))
    intro x y z
    apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j = i
      · simp [put,hj]
        have h := two b
        calc
          _ = b + b + (b + (x.2+y.2+z.2)) := by rw [h, zero_add]
          _ = _ := by abel
      · simp [put,hj]
  obtain ⟨d,r,hr,e⟩ := difference F hF (by
    intro x; apply Prod.ext
    · exact twice _
    · funext j; exact two _)
  let R := fun x => if g x = 1 then r x else 0
  have hR : Mask R := cut hr (P:=fun x => g x = 1) hg
  have h0 : Mask (fun x => F (x,0)) :=
    pull hF (g:=fun x => (x,0)) (by intro x y z; simp [Prod.mk_add_mk])
  have eq (x : D s) : f (put i x (b + g x)) = F (x,0) + 2^d * R x := by
    change F (x,g x) = _
    unfold R
    rcases casesB (g x) with h|h
    · simp [h]
    · rw [h,if_pos rfl,← e x]; ring
  simp_rw [eq]
  rw [sum_add_distrib,← mul_sum,pow_succ,mul_two]
  exact plus (hv _ h0) (by simpa using scale (hv _ hR) (d:ℤ))

def val (a : Gate) (x : D s) : B :=
  match a with
  | .input i => if h : i < s then x.1 ⟨i,h⟩ else 0
  | .constant b => b
  | .neg j => 1 + x.2 j
  | .xor js => (js.map x.2).sum
  | .and js => (js.map x.2).prod
  | .or js => 1 + (js.map (fun j => 1 + x.2 j)).prod

lemma affineSum (js : List ℕ) : Aff (fun x : D s => (js.map x.2).sum) := by
  intro x y z
  induction js with
  | nil => simp
  | cons j js ih => simp only [List.map_cons,List.sum_cons,Prod.snd_add,Pi.add_apply] at ih ⊢; rw [ih]; abel

lemma prodTest (js : List ℕ) (g : ℕ → D s → B) (ag : ∀ j, Aff (g j)) (x y z : D s)
    (hx : (js.map (fun j => g j x)).prod = 1)
    (hy : (js.map (fun j => g j y)).prod = 1)
    (hz : (js.map (fun j => g j z)).prod = 1) :
    (js.map (fun j => g j (x+y+z))).prod = 1 := by
  have all (u : D s) (h : (js.map (fun j => g j u)).prod = 1) (j) (hj : j ∈ js) : g j u = 1 := by
    rcases casesB (g j u) with e|e
    · have hh : (0:B) ∈ (js.map (fun j => g j u)) := List.mem_map.mpr ⟨j,hj,e⟩
      exact False.elim (zero_ne_one ((List.prod_eq_zero hh).symm.trans h))
    · exact e
  apply List.prod_eq_one
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  rw [ag j,all x hx j hj,all y hy j hj,all z hz j hj,two,zero_add]

lemma gate {v : Word u → D s} {n : ℕ} (hv : Good v n) (i : ℕ) (a : Gate) :
    Good (fun x => put i (v x) (val a (v x))) (if a.nonlinear then n+1 else n) := by
  have neg (j : ℕ) : Aff (fun x : D s => 1 + x.2 j) := by
    intro x y z
    simp only [Prod.snd_add, Pi.add_apply]
    calc
      _ = (1:B)+1+(1+(x.2 j + y.2 j + z.2 j)) := by rw [two,zero_add]
      _ = _ := by abel
  cases a with
  | input j =>
    apply skip hv
    intro x y z
    by_cases h : j < s <;> simp [val,h]
  | constant b => exact skip hv i (g:=fun _ => b) (by intro x y z; rw [two,zero_add])
  | neg j => exact skip hv i (neg j)
  | xor js => exact skip hv i (affineSum js)
  | and js =>
    simpa only [Gate.nonlinear,if_true,val,zero_add] using
      step hv i 0 _ (prodTest js (fun j x => x.2 j) (fun _ _ _ _ => rfl))
  | or js => exact step hv i 1 _ (prodTest js (fun j x => 1 + x.2 j) neg)

lemma eval_eq (a : Gate) (x : D s) (l : List B)
    (h : ∀ j ∈ a.parents, x.2 j = l.getD j 0) : val a x = a.eval x.1 l := by
  cases a <;> simp only [Gate.parents,Gate.eval,val] at h ⊢
  · rw [h _ (by simp)]
  · rw [List.map_congr_left h]
  · rw [List.map_congr_left h]
  · congr 2
    apply List.map_congr_left
    intro j hj
    rw [h j hj]

def run (gs : List Gate) (x : Word s) : List B :=
  gs.foldl (fun v g => v ++ [g.eval x v]) []
lemma runSnoc (gs : List Gate) (a : Gate) (x : Word s) :
    run (gs++[a]) x = run gs x ++ [a.eval x (run gs x)] := by
  simp [run,List.foldl_append]
lemma lengthRun (gs : List Gate) (x : Word s) : (run gs x).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs a ih => simp [runSnoc,ih]

open Classical in
def cost (C : Circuit s) (n : ℕ) :=
  ((range n).filter (fun i => C.ancestor i ∧ (C.gates.getD i (.constant 0)).nonlinear = true)).card

lemma simulate (C : Circuit s) (L : Word u → Word s) (hL : Aff L) (n : ℕ) (hn : n ≤ C.gates.length) :
    ∃ v : Word u → D s, Good v (cost C n) ∧ (∀ x, (v x).1 = L x) ∧
      ∀ x j, j < n → C.ancestor j → (v x).2 j = (run (C.gates.take n) (L x)).getD j 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun x => (L x,0),?_,fun _ => rfl,by simp⟩
    intro f hf
    simpa [cost] using base (s:=u) (pull hf (g:=fun x : Word u => (L x,0))
      (by intro x y z; simp [Prod.mk_add_mk,hL x y z]))
  | succ n ih =>
    obtain ⟨v,hv,hx,hj⟩ := ih (by omega)
    have lt : n < C.gates.length := hn
    let a := C.gates[n]
    rw [List.take_succ_eq_append_getElem lt]
    have len (x : Word u) : (run (C.gates.take n) (L x)).length = n := by
      rw [lengthRun,List.length_take,min_eq_left lt.le]
    have old (x : Word u) (j : ℕ) (hj' : j < n) (hj'' : C.ancestor j) :
        (v x).2 j = (run (C.gates.take n ++ [a]) (L x)).getD j 0 := by
      rw [runSnoc,List.getD_append _ _ _ _ (by rwa [len])]
      exact hj x j hj' hj''
    by_cases ha : C.ancestor n
    · have co : cost C (n+1) = if a.nonlinear then cost C n + 1 else cost C n := by
        unfold cost
        rw [range_add_one,filter_insert]
        simp only [ha,true_and,List.getD_eq_getElem _ _ lt,a]
        split
        · exact card_insert_of_notMem (by simp)
        · rfl
      refine ⟨fun x => put n (v x) (val a (v x)),co.symm ▸ gate hv n a,hx,?_⟩
      intro x j hj' hj''
      change (if j = n then val a (v x) else (v x).2 j) = _
      split
      · rename_i e
        subst j
        rw [eval_eq a _ (run (C.gates.take n) (L x)) (by
          intro k hk
          exact hj x k (C.earlier n lt k hk) (Relation.ReflTransGen.tail ha ⟨lt,hk⟩)),hx,runSnoc]
        rw [List.getD_eq_getElem _ _ (by simp [len]),List.getElem_append_right (by rw [len])]
        simp [len,a]
      · exact old x j (by omega) hj''
    · have co : cost C (n+1) = cost C n := by
        unfold cost
        rw [range_add_one,filter_insert]
        simp [ha]
      rw [co]
      refine ⟨v,hv,hx,fun x j hj' hj'' => old x j ?_ hj''⟩
      have : j ≠ n := fun e => ha (e ▸ hj'')
      omega

lemma restricted (q : ℕ) (f : Word s → B) (hf : InCircuitClass q f)
    (L : Word u → Word s) (hL : Aff L) :
    SignedDyadic (2^q) (acceptance (fun x => f (L x))) := by
  obtain ⟨C,hq,rfl⟩ := hf
  obtain ⟨v,hv,_,he⟩ := simulate C L hL C.gates.length le_rfl
  have hm : Mask (fun y : D s => bitReal (y.2 C.out.val)) := by
    constructor
    · intro x hx
      unfold bitReal at *
      split_ifs at * <;> simp_all
    · intro x y z hx hy hz
      simp [bitReal] at hx hy hz
      simp [bitReal,hx,hy,hz,two]
  have h := hv _ hm
  have heq (x : Word u) : (v x).2 C.out.val = C.eval (L x) := by
    simpa [Circuit.eval,run] using he x C.out.val C.out.isLt Relation.ReflTransGen.refl
  simp_rw [heq] at h
  have h' := scale h (-(u:ℤ))
  rw [zpow_neg,zpow_natCast,mul_comm,← div_eq_mul_inv] at h'
  unfold acceptance uniformAverage
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  push_cast
  obtain ⟨l,σ,j,hl,hs,e⟩ := h'
  exact ⟨l,σ,j,hl.trans (Nat.pow_le_pow_right (by decide) (show cost C C.gates.length ≤ q from hq)),hs,e⟩

lemma cubeRep (q : ℕ) (f : Word s → B) (hf : InCircuitClass q f) (x : Word s)
    (d : Fin u → Word s) : SignedDyadic (2^q) (cubeMean f x d) := by
  apply restricted q f hf (cubeVertex x d)
  intro a b c
  funext i
  simp only [cubeVertex, Pi.add_apply,add_mul,sum_add_distrib]
  have hx := two (x i)
  calc
    _ = x i + x i + (x i + (∑ j, a j * d j i) + (∑ j, b j * d j i) + ∑ j, c j * d j i) := by
      rw [hx,zero_add]; abel
    _ = _ := by abel
end Elim88
open Finset PolynomialSampling137.OneThird.Supplement
namespace Gap86

def Grid (u z : ℝ) : Prop := ∃ k : ℤ, z = k * u

lemma gridPower {i j : ℤ} (h : i ≤ j) : Grid (2 ^ i) (2 ^ j) := by
  refine ⟨(2 : ℤ) ^ (j-i).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    sub_add_cancel]

lemma Grid.pos {u z : ℝ} (h : Grid u z) (hu : 0 < u) (hz : 0 < z) : u ≤ z := by
  obtain ⟨k, rfl⟩ := h
  have hk : (0:ℝ) < k := pos_of_mul_pos_left hz hu.le
  have hk' : (0:ℤ) < k := by exact_mod_cast hk
  have h1 : (1:ℤ) ≤ k := by omega
  exact le_mul_of_one_le_left hu.le (by exact_mod_cast h1)

lemma gridGap (m : ℕ) {z : ℝ} (hz : Grid (1 / (4:ℝ)^m) z) :
    1 / (3 * (4:ℝ)^m) ≤ |z - 1/3| := by
  obtain ⟨k, rfl⟩ := hz
  have h4 : (4 : ℤ)^m % 3 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have hk : 1 ≤ |3*k - (4:ℤ)^m| := Int.one_le_abs (by omega)
  have hr : (1:ℝ) ≤ |3 * (k:ℝ) - (4:ℝ)^m| := by exact_mod_cast hk
  apply (div_le_iff₀ (by positivity : 0 < 3*(4:ℝ)^m)).mpr
  rw [← abs_of_pos (by positivity : 0 < 3*(4:ℝ)^m), ← abs_mul]
  rw [show (k * (1 / (4:ℝ)^m) - 1 / 3) * (3 * (4:ℝ)^m) = 3 * k - (4:ℝ)^m by
    field_simp
    ]
  exact hr

lemma gridSum {l : ℕ} (σ j : Fin l → ℤ) {b : ℤ} (h : ∀ i, b ≤ j i) :
    Grid (2 ^ b) (∑ i, (σ i : ℝ) * 2 ^ j i) := by
  choose k hk using fun i => gridPower (h i)
  refine ⟨∑ i, σ i * k i, ?_⟩
  push_cast
  rw [sum_mul]
  simp_rw [hk, mul_assoc]

lemma empty {z : ℝ} (h : SignedDyadic 0 z) : z = 0 := by
  obtain ⟨l, σ, j, hl, _, rfl⟩ := h
  have : l = 0 := by omega
  subst l
  simp

lemma peel {m : ℕ} {z : ℝ} (h : SignedDyadic (m+1) z) (hz : z ≠ 0) :
    ∃ (b s : ℤ), (s = 1 ∨ s = -1) ∧ Grid (2^b) z ∧
      SignedDyadic m (z - (s:ℝ) * 2 ^ b) := by
  obtain ⟨l, σ, j, hl, hs, rfl⟩ := h
  cases l with
  | zero => simp at hz
  | succ l =>
    obtain ⟨i, _, hi⟩ := univ.exists_min_image j univ_nonempty
    refine ⟨j i, σ i, hs i, gridSum σ j (fun x => hi x (mem_univ x)),
      l, fun x => σ (i.succAbove x), fun x => j (i.succAbove x), by omega,
      fun x => hs _, ?_⟩
    rw [Fin.sum_univ_succAbove _ i, add_sub_cancel_left]

lemma pow4 (m : ℕ) : (2:ℝ) ^ (-(2 * (m:ℤ))) = 1 / (4:ℝ)^m := by
  rw [zpow_neg, one_div, show 2 * (m:ℤ) = ((2*m:ℕ):ℤ) by omega, zpow_natCast, pow_mul]
  norm_num

lemma gap (m : ℕ) (z : ℝ) (hz : SignedDyadic m z) :
    1 / (3 * (4:ℝ)^m) ≤ |z - 1/3| := by
  induction m generalizing z with
  | zero => rw [empty hz]; norm_num
  | succ m ih =>
    by_cases h0 : z = 0
    · exact gridGap _ ⟨0, by simp [h0]⟩
    obtain ⟨b,s,hs,⟨k,hk⟩,ht⟩ := peel hz h0
    rcases le_total (-(2 * ((m+1:ℕ):ℤ))) b with hb|hb
    · apply gridGap
      rw [← pow4]
      obtain ⟨r,hr⟩ := gridPower hb
      exact ⟨k*r, by rw [hk, hr, Int.cast_mul, mul_assoc]⟩
    have hu := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
    rw [pow4] at hu
    have hA : |(s:ℝ) * 2 ^ b| ≤ 1 / (4:ℝ)^(m+1) := by
      rcases hs with rfl|rfl <;> simpa [abs_of_pos (by positivity : (0:ℝ) < 2 ^ b)] using hu
    have hB := ih _ ht
    rw [sub_right_comm] at hB
    have hC := hB.trans (abs_sub _ _)
    have hD : 1 / (3 * (4:ℝ)^m) =
        1 / (3 * (4:ℝ)^(m+1)) + 1 / (4:ℝ)^(m+1) := by
      rw [pow_succ]
      field_simp
      ring
    linarith


open PolynomialSampling137.OneThird
lemma fixedGrid {p : ℝ} (hp : NonDyadic p) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, Grid (2 ^ (-(n:ℤ))) z → ε ≤ |z-p| := by
  let u := (2:ℝ) ^ (-(n:ℤ))
  have hu : 0 < u := by positivity
  let k := ⌊p/u⌋
  have hl : (k:ℝ) * u < p := by
    refine ((le_div_iff₀ hu).mp (Int.floor_le (p/u))).lt_of_ne ?_
    intro he
    apply hp
    refine ⟨k,n,?_⟩
    simpa [k,u,zpow_neg,div_eq_mul_inv] using he.symm
  have hr : p < ((k:ℝ)+1)*u := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one _)
  refine ⟨min (p-k*u) (((k:ℝ)+1)*u-p), lt_min (by linarith) (by linarith), ?_⟩
  rintro z ⟨j,rfl⟩
  change _ ≤ |(j:ℝ)*u - p|
  rcases le_or_gt j k with h|h
  · have h' := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k by exact_mod_cast h) hu.le
    exact (min_le_left _ _).trans (by linarith [neg_le_abs ((j:ℝ)*u-p)])
  · have h' := mul_le_mul_of_nonneg_right
      (show (k:ℝ)+1 ≤ j by exact_mod_cast Int.add_one_le_iff.mpr h) hu.le
    exact (min_le_right _ _).trans (by linarith [le_abs_self ((j:ℝ)*u-p)])

lemma separate {p : ℝ} (hp : NonDyadic p) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, SignedDyadic m z → δ ≤ |z-p| := by
  induction m with
  | zero =>
    obtain ⟨ε,hε,he⟩ := fixedGrid hp 0
    exact ⟨ε,hε,fun z hz => he z ⟨0,by simp [empty hz]⟩⟩
  | succ m ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (2:ℝ)⁻¹ < 1)
    obtain ⟨ε,hε,he⟩ := fixedGrid hp n
    refine ⟨min ε (δ/2),lt_min hε (half_pos hδ),fun z hz => ?_⟩
    by_cases h0 : z = 0
    · exact (min_le_left _ _).trans (he z ⟨0, by simp [h0]⟩)
    obtain ⟨b,s,hs,⟨k,hk⟩,ht⟩ := peel hz h0
    rcases le_total (-(n:ℤ)) b with hb|hb
    · obtain ⟨r,hr⟩ := gridPower hb
      exact (min_le_left _ _).trans (he z ⟨k*r, by rw [hk,hr,Int.cast_mul,mul_assoc]⟩)
    have hu := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hu
    have hA : |(s:ℝ) * 2 ^ b| ≤ δ/2 := by
      rcases hs with rfl|rfl <;> simpa [abs_of_pos (by positivity : (0:ℝ) < 2 ^ b)] using hu.trans hn.le
    have hB := h _ ht
    rw [sub_right_comm] at hB
    exact (min_le_right _ _).trans (by linarith [hB.trans (abs_sub _ _)])

end Gap86

open PolynomialSampling137.OneThird Finset Real
namespace Amplify89
open scoped ENNReal
abbrev B := ZMod 2
lemma bits (x : B) : x = 0 ∨ x = 1 := by revert x; decide
lemma sumBits (f : B → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [show (univ : Finset B) = {0,1} by decide]
  simp

def coin (p : ℝ) (b : B) := if b = 1 then p else 1-p
def dev (p : ℝ) (b : B) := bitReal b - p
def width (p : ℝ) := max p (1-p)
variable {s n t : ℕ} {p : ℝ}

lemma law (hp : 0 < p) (hq : p < 1) : ∃ P : PMF B, mass P = coin p := by
  have hn (x : B) : 0 ≤ coin p x := by unfold coin; split <;> linarith
  have h : ∑ x, ENNReal.ofReal (coin p x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hn x),sumBits]
    simp [coin]
  refine ⟨PMF.ofFintype _ h,?_⟩
  funext x
  rw [mass, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hn x)]
open MeasureTheory ProbabilityTheory
lemma centered {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ x y, |f x - f y| ≤ a) (t : ℝ) :
    ∑ x, mass p x * Real.exp (t * (f x - expectation p f)) ≤ Real.exp (a^2 * t^2 / 8) := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  obtain ⟨x, _⟩ := p.support_nonempty
  obtain ⟨b, _, hb⟩ := univ.exists_min_image f ⟨x, mem_univ _⟩
  have hi : ∀ᵐ y ∂p.toMeasure, f y ∈ Set.Icc (f b) (f b + a) :=
    Filter.Eventually.of_forall fun y => ⟨hb y (mem_univ _), by linarith [(abs_le.mp (h y b)).2]⟩
  have he := (hasSubgaussianMGF_of_mem_Icc (measurable_of_finite f).aemeasurable hi).mgf_le t
  unfold mgf at he
  simp only [PMF.integral_eq_sum, smul_eq_mul, add_sub_cancel_left, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha] at he
  unfold expectation mass
  convert he using 2
  ring

lemma product (hp : 0 < p) (hq : p < 1) (g : Fin n → B → ℝ)
    (hg : ∀ i x y, |g i x - g i y| ≤ width p)
    (hz : ∀ i, ∑ x, coin p x * g i x = 0) (r : ℝ) :
    ∑ y : Word n, bernoulliProductMass p n y * exp (r * ∑ i, g i (y i)) ≤
      exp (n * (width p ^ 2 * r ^ 2 / 8)) := by
  classical
  obtain ⟨P,hP⟩ := law hp hq
  let w := fun (i : Fin n) (x : B) => coin p x * exp (r * g i x)
  calc
    _ = ∏ i, ∑ x, w i x := by
      rw [Fintype.prod_sum w]
      apply sum_congr rfl
      intro y _
      simp only [w,coin,bernoulliProductMass,mul_sum,Real.exp_sum,prod_mul_distrib]
    _ ≤ ∏ _i : Fin n, exp (width p ^ 2 * r ^ 2 / 8) := by
      apply prod_le_prod
      · intro i _
        exact sum_nonneg fun x _ => mul_nonneg (by rw [← hP]; exact ENNReal.toReal_nonneg) (exp_pos _).le
      · intro i _
        have hc := centered P (g i) (hp.le.trans (le_max_left p (1-p))) (hg i) r
        simpa only [expectation,hP,hz i,sub_zero,w,width] using hc
    _ = _ := by rw [← Real.exp_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma lawSum (p : ℝ) :
    ∑ y : Word n, bernoulliProductMass p n y = 1 := by
  classical
  have h : ∑ x, coin p x = 1 := by rw [sumBits]; simp [coin]
  change ∑ y : Word n, (∏ i, coin p (y i)) = 1
  simpa only [h,prod_const_one] using
    (Fintype.prod_sum (fun (_ : Fin n) (x : B) => coin p x)).symm

variable {A D : Type} [Fintype A] [Fintype D]
lemma swap (g : A → D → ℝ) :
    uniformAverage (fun a => uniformAverage (g a)) =
      uniformAverage (fun d => uniformAverage (fun a => g a d)) := by
  unfold uniformAverage
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]
lemma avmono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : uniformAverage f ≤ uniformAverage g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)
lemma avconst [Nonempty A] (r : ℝ) : uniformAverage (fun _ : A => r) = r := by
  simp [uniformAverage,mul_div_cancel_left₀, Fintype.card_ne_zero]
lemma avsum (g : A → D → ℝ) :
    uniformAverage (fun x => ∑ i, g x i) = ∑ i, uniformAverage (fun x => g x i) := by
  unfold uniformAverage
  rw [sum_comm,sum_div]
lemma avmul (g : A → ℝ) (k : ℝ) : uniformAverage (fun x => k * g x) = k * uniformAverage g := by
  unfold uniformAverage
  rw [← mul_sum,mul_div_assoc]
lemma avpair (g : A × D → ℝ) :
    uniformAverage g = uniformAverage (fun x => uniformAverage (fun y => g (x,y))) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type, Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring
lemma uniform [AddCommGroup A] [AddCommGroup D] (L : A → D)
    (hL : ∀ a b, L (a+b) = L a + L b) (hs : Function.Surjective L) (g : D → ℝ) :
    uniformAverage (fun a => g (L a)) = uniformAverage g := by
  have h (d : D) : uniformAverage (fun a => g (L a + d)) = uniformAverage (fun a => g (L a)) := by
    obtain ⟨c,rfl⟩ := hs d
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun a => by simp [hL])
  have e (a : A) : uniformAverage (fun d => g (L a + d)) = uniformAverage g := by
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft (L a)) _ _ (fun _ => rfl)
  have H := swap (fun d a => g (L a + d))
  simpa only [h,e,avconst] using H

abbrev Params (s t : ℕ) := Word s × (Fin t → Word s)
def V (v : Word t) (a : Params s t) := cubeVertex a.1 a.2 v
lemma linearV (v : Word t) (a b : Params s t) : V v (a+b) = V v a + V v b := by
  funext i
  simp [V,cubeVertex,mul_add,sum_add_distrib]
  abel
lemma singleV (v : Word t) (g : Word s → ℝ) :
    uniformAverage (fun a : Params s t => g (V v a)) = uniformAverage g := by
  apply uniform _ (linearV v)
  intro x
  exact ⟨(x,0),by funext k; simp [V,cubeVertex]⟩

lemma doubleV (v w : Word t) (h : v ≠ w) (g : Word s → Word s → ℝ) :
    uniformAverage (fun a : Params s t => g (V v a) (V w a)) =
      uniformAverage (fun x => uniformAverage (g x)) := by
  let L := fun a : Params s t => (V v a,V w a)
  have hs : Function.Surjective L := by
    rintro ⟨x,y⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    let dir := fun i : Fin t => if i = j then y-x else (0:Word s)
    have e (b : Word s) (u : Word t) (k : Fin s) :
        V u (b,dir) k = b k + u j * (y k - x k) := by
      unfold V cubeVertex
      rw [sum_eq_single j]
      · simp [dir]
      · intro i _ hi; simp [dir,hi]
      · simp
    have neg (a b : B) : a + (b-a) = b := by abel
    have neg' (a b : B) : b + (b-a) = a := by
      revert a b; decide
    rcases bits (v j) with hv|hv <;> rcases bits (w j) with hw|hw
    · exact (hj (hv.trans hw.symm)).elim
    · exact ⟨(x,dir),Prod.ext (by funext k; simp [L,e,hv]) (by funext k; simp [L,e,hw,neg])⟩
    · exact ⟨(y,dir),Prod.ext (by funext k; simp [L,e,hv,neg']) (by funext k; simp [L,e,hw])⟩
    · exact (hj (hv.trans hw.symm)).elim
  exact (uniform L (fun a b => Prod.ext (linearV _ _ _) (linearV _ _ _)) hs
    (fun z => g z.1 z.2)).trans (avpair _)

lemma bernPos (hp : 0 < p) (hq : p < 1) (y : Word n) :
    0 ≤ bernoulliProductMass p n y := prod_nonneg fun i _ => by split <;> linarith

lemma clip (hp : 0 < p) (hq : p < 1) (Q : Word s → Word n) :
    ∃ f : Word s → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      uniformAverage f = overlap (samplerMass Q) (bernoulliProductMass p n) ∧
      ∀ g : Word n → ℝ, (∀ y, 0 ≤ g y) →
        uniformAverage (fun x => f x * g (Q x)) ≤ ∑ y, bernoulliProductMass p n y * g y := by
  classical
  let M := bernoulliProductMass p n
  let P := samplerMass Q
  let w := fun y => min (P y) (M y) / P y
  have pos (y) : 0 ≤ P y := by unfold P samplerMass uniformAverage; positivity
  have hw (y) : 0 ≤ w y ∧ w y ≤ 1 := by
    have hm : 0 ≤ M y := bernPos hp hq _
    refine ⟨div_nonneg (le_min (pos y) hm) (pos y),?_⟩
    rcases (pos y).eq_or_lt with h|h
    · simp [w,← h]
    exact (div_le_one h).mpr (min_le_left _ _)
  have ev (g : Word n → ℝ) : uniformAverage (fun x => w (Q x) * g (Q x)) =
      ∑ y, min (P y) (M y) * g y := by
    have e (y) : min (P y) (M y) * g y = P y * (w y * g y) := by
      rw [← mul_assoc]
      rcases (pos y).eq_or_lt with h|h
      · rw [← h,min_eq_left (show 0 ≤ M y from bernPos hp hq _),zero_mul, zero_mul, zero_mul]
      · rw [show P y * w y = _ from mul_div_cancel₀ _ h.ne']
    simp_rw [e]
    unfold P samplerMass uniformAverage
    simp_rw [div_mul_eq_mul_div,sum_mul]
    rw [← sum_div,sum_comm]
    simp
  refine ⟨fun x => w (Q x), fun x => hw _,?_,fun g hg => (ev g).trans_le ?_⟩
  · simpa only [mul_one,overlap,P,M] using ev (fun _ => 1)
  · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (hg y)

def score (p : ℝ) (y z : Word n) (i : Fin n) := dev p (y i) * dev p (z i)
def test (p : ℝ) (v w : Word t) (y z : Word n) :=
  ∑ i, (score p y z i - (if v = w then p*(1-p) else 0))

lemma diag (hp : 0 < p) (hq : p < 1) (v : Word t) (r : ℝ) :
    ∑ y : Word n, bernoulliProductMass p n y * exp (r * test p v v y y) ≤
      exp (n * (width p ^ 2 * r ^ 2 / 8)) := by
  simp only [test,score,if_true]
  apply product hp hq (fun (_ : Fin n) b => dev p b * dev p b - p*(1-p))
  · intro i x y
    have a : p ≤ width p := le_max_left _ _
    have b : 1-p ≤ width p := le_max_right _ _
    rcases bits x with rfl|rfl <;> rcases bits y with rfl|rfl <;>
      rw [abs_le] <;> constructor <;> simp only [dev,bitReal,zero_ne_one,if_false,if_true] <;> nlinarith
  · intro i
    rw [sumBits]
    simp [coin,dev,bitReal]
    ring

lemma off (hp : 0 < p) (hq : p < 1) {v w : Word t} (h : v ≠ w) (y : Word n) (r : ℝ) :
    ∑ z : Word n, bernoulliProductMass p n z * exp (r * test p v w y z) ≤
      exp (n * (width p ^ 2 * r ^ 2 / 8)) := by
  simp only [test,score,if_neg h,sub_zero]
  apply product hp hq (fun i b => dev p (y i) * dev p b)
  · intro i x z
    have a : p ≤ width p := le_max_left _ _
    have b : 1-p ≤ width p := le_max_right _ _
    rcases bits x with rfl|rfl <;> rcases bits z with rfl|rfl <;>
      rcases bits (y i) with e|e <;> rw [e] <;>
      rw [abs_le] <;> constructor <;> simp only [dev,bitReal,zero_ne_one,if_false,if_true] <;> nlinarith
  · intro i
    rw [sumBits]
    simp [coin,dev,bitReal]
    ring

def W (f : Word s → ℝ) (a : Params s t) := ∏ v, f (V v a)
def S (Q : Word s → Word n) (p : ℝ) (a : Params s t) (z : Word t × Word t) :=
  test p z.1 z.2 (Q (V z.1 a)) (Q (V z.2 a))

lemma weighted (hp : 0 < p) (hq : p < 1) (Q : Word s → Word n) (f : Word s → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hc : ∀ g : Word n → ℝ, (∀ y, 0 ≤ g y) →
        uniformAverage (fun x => f x * g (Q x)) ≤ ∑ y, bernoulliProductMass p n y * g y)
    (r : ℝ) (z : Word t × Word t) :
    uniformAverage (fun a : Params s t => W f a * exp (r*S Q p a z)) ≤
      exp (n * (width p ^ 2 * r ^ 2 / 8)) := by
  obtain ⟨v,w⟩ := z
  have sub (a : Params s t) (T : Finset (Word t)) :
      W f a ≤ ∏ i ∈ T, f (V i a) :=
    prod_le_prod_of_subset_of_le_one (subset_univ T) (fun i _ => (hf _).1) (fun i _ _ => (hf _).2)
  by_cases he : v = w
  · subst w
    let g := fun y : Word n => exp (r * test p v v y y)
    refine le_trans ?_ ((hc g (fun _ => (exp_pos _).le)).trans (diag hp hq v r))
    rw [← singleV v (fun x => f x * g (Q x))]
    exact avmono fun a => mul_le_mul_of_nonneg_right (by simpa using sub a {v}) (exp_pos _).le
  let g := fun x y : Word s => f x * (f y * exp (r * test p v w (Q x) (Q y)))
  let C := exp (n * (width p ^ 2 * r ^ 2 / 8))
  calc
    _ ≤ uniformAverage (fun a : Params s t => g (V v a) (V w a)) := by
      apply avmono
      intro a
      unfold g
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa [he] using sub a {v,w}) (exp_pos _).le
    _ = _ := doubleV v w he g
    _ ≤ uniformAverage (fun x => f x * C) := by
      apply avmono
      intro x
      unfold g
      rw [avmul]
      exact mul_le_mul_of_nonneg_left ((hc (fun y => exp (r * test p v w (Q x) y))
        (fun _ => (exp_pos _).le)).trans (off hp hq he (Q x) r)) (hf x).1
    _ ≤ _ := by
      have b := hc (fun _ => C) (fun _ => (exp_pos _).le)
      rwa [← sum_mul,lawSum,one_mul] at b

lemma lowerMean {δ : ℝ} (hd : 0 < δ) (Q : Word s → Word n)
    (hg : CubeGap t p δ Q) (a : Params s t) :
    n * (δ^2 - p*(1-p)/(2:ℝ)^t) ≤ uniformAverage (S Q p a) := by
  unfold S test
  rw [avsum]
  conv_lhs => rw [← Fintype.card_fin n, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  let b := fun v : Word t => bitReal (Q (V v a) i)
  have h : δ^2 ≤ (uniformAverage b - p)^2 := by
    rw [← sq_abs (uniformAverage b - p)]
    exact pow_le_pow_left₀ hd.le (hg a.1 a.2 i) 2
  apply le_trans (sub_le_sub h (le_refl _))
  let d := fun v => b v - p
  change _ ≤ uniformAverage (fun z : Word t × Word t =>
    d z.1 * d z.2 - if z.1 = z.2 then p*(1-p) else 0)
  have hK : (Fintype.card (Word t) : ℝ) = (2:ℝ)^t := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; norm_cast
  unfold uniformAverage
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp_rw [sum_sub_distrib,← mul_sum, sum_ite_eq, if_pos (mem_univ _)]
  rw [← sum_mul, sum_const,card_univ,nsmul_eq_mul,hK]
  unfold d
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hK]
  apply le_of_eq
  field_simp

lemma exponential [Nonempty A] (g : A → ℝ) (b : ℝ) (h : b ≤ uniformAverage g) :
    exp b ≤ uniformAverage (fun i => exp (g i)) := by
  have hl := avmono (f:=fun i => g i - b + 1) (g:=fun i => exp (g i) / exp b)
    (fun i => by rw [← Real.exp_sub]; exact Real.add_one_le_exp _)
  have hv : uniformAverage (fun i => g i - b + 1) = uniformAverage g - b + 1 := by
    unfold uniformAverage
    rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    field_simp
  have he : uniformAverage (fun i => exp (g i) / exp b) =
      uniformAverage (fun i => exp (g i)) / exp b := by
    unfold uniformAverage
    rw [← sum_div,div_right_comm]
  rw [hv,he,le_div_iff₀ (exp_pos _)] at hl
  exact (le_mul_of_one_le_left (exp_pos b).le (by linarith : 1 ≤ uniformAverage g - b + 1)).trans hl

lemma amplify (hp : 0 < p) (hq : p < 1) (Q : Word s → Word n) (f : Word s → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hc : ∀ g : Word n → ℝ, (∀ y, 0 ≤ g y) →
        uniformAverage (fun x => f x * g (Q x)) ≤ ∑ y, bernoulliProductMass p n y * g y)
    {δ : ℝ} (hd : 0 < δ) (hg : CubeGap t p δ Q) (r : ℝ) (hr : 0 ≤ r) :
    cubeAverage t f ≤ exp (n * (width p ^ 2 * r ^ 2 / 8) -
      r * (n * (δ^2 - p*(1-p)/(2:ℝ)^t))) := by
  let b := r * (n * (δ^2 - p*(1-p)/(2:ℝ)^t))
  let c := exp (n * (width p ^ 2 * r ^ 2 / 8))
  let G := fun (a : Params s t) z => W f a * exp (r*S Q p a z)
  have hm (a : Params s t) : exp b * W f a ≤ uniformAverage (G a) := by
    have he := exponential (fun z => r*S Q p a z) b
      (by rw [avmul]; exact mul_le_mul_of_nonneg_left (lowerMean hd Q hg a) hr)
    unfold G
    rw [avmul,mul_comm]
    exact mul_le_mul_of_nonneg_left he (prod_nonneg fun i _ => (hf _).1)
  have hb := avmono hm
  rw [avmul,swap G] at hb
  have hc' : uniformAverage (fun z => uniformAverage (fun a => G a z)) ≤ c :=
    (avmono (g:=fun _ => c) (fun z => weighted hp hq Q f hf hc r z)).trans_eq (avconst c)
  rw [Real.exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  have hcub : uniformAverage (W (s:=s) (t:=t) f) = cubeAverage t f := avpair _
  rw [← hcub]
  exact hb.trans hc'

lemma squareAv [Nonempty A] (g : A → ℝ) :
    (uniformAverage g)^2 ≤ uniformAverage (fun a => g a ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold uniformAverage
  field_simp
  nlinarith

def splitDir (X : Type) (u : ℕ) : X × (Fin u → X) ≃ (Fin (u+1) → X) :=
  Fin.consEquiv (fun _ => X)

lemma prodSplit (f : Word s → ℝ) (x y : Word s) (h : Fin t → Word s) :
    W f (x,splitDir _ t (y,h)) = W f (x,h) * W f (x+y,h) := by
  let G := fun v : Word (t+1) => f (cubeVertex x (splitDir _ t (y,h)) v)
  have he (b : B) (v : Word t) :
      G (splitDir B t (b,v)) = f (cubeVertex (x + b • y) h v) := by
    unfold G
    congr 1
    funext i
    change x i + ∑ j, (Fin.cons b v : Word (t+1)) j * (Fin.cons y h : Fin (t+1) → Word s) j i = _
    rw [Fin.sum_univ_succ]
    simp [cubeVertex,add_assoc]
  change (∏ v, G v) = _
  rw [← Equiv.prod_comp (splitDir B t) G, Fintype.prod_prod_type,
    show (univ : Finset B) = {0,1} by decide]
  simp [he,W,V]

lemma avDir (g : (Fin (t+1) → Word s) → ℝ) :
    uniformAverage g = uniformAverage (fun h : Fin t → Word s =>
      uniformAverage (fun y : Word s => g (splitDir _ t (y,h)))) := by
  have e : uniformAverage g = uniformAverage (fun z => g (splitDir _ t z)) := by
    unfold uniformAverage
    rw [Equiv.sum_comp,Fintype.card_congr (splitDir (Word s) t)]
  rw [e,avpair,swap]

lemma recur (f : Word s → ℝ) (t : ℕ) :
    (cubeAverage t f)^2 ≤ cubeAverage (t+1) f := by
  have e (h : Fin t → Word s) (x : Word s) :
      uniformAverage (fun y => W f (x,h) * W f (x+y,h)) =
        uniformAverage (fun y => W f (y,h)) * W f (x,h) := by
    rw [avmul,mul_comm]
    congr 1
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  change (uniformAverage (fun x : Word s => uniformAverage (fun h : Fin t → Word s => W f (x,h))))^2 ≤
    uniformAverage (fun x : Word s => uniformAverage (fun h : Fin (t+1) → Word s => W f (x,h)))
  simp_rw [avDir (t:=t) (s:=s),prodSplit,e]
  rw [swap, swap (fun x h => uniformAverage (fun y => W f (y,h)) * W f (x,h))]
  simp_rw [avmul,← sq]
  exact squareAv _

lemma cubeLower (t : ℕ) (f : Word s → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (uniformAverage f) ^ (2 ^ t) ≤ cubeAverage t f := by
  induction t with
  | zero =>
    have h (x : Word s) (d : Fin 0 → Word s) (v : Word 0) : cubeVertex x d v = x := by
      funext i; simp [cubeVertex]
    simp [cubeAverage,h,Word,avconst]
  | succ t ih =>
    rw [pow_succ,pow_mul]
    have hn : 0 ≤ uniformAverage f :=
      div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity)
    exact (pow_le_pow_left₀ (pow_nonneg hn _) ih 2).trans (recur f t)

end Amplify89
open Amplify89 PolynomialSampling137.OneThird Finset

theorem amplification89 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℕ) (ht : 1 ≤ t) (δ : ℝ) (hδ : 0 < δ)
    (s n : ℕ) (Q : Word s → Word n) (hgap : CubeGap t p δ Q)
    (hthreshold : p * (1 - p) / (2 : ℝ) ^ t < δ ^ 2) :
    overlap (samplerMass Q) (bernoulliProductMass p n) ≤
      Real.exp (-(2 / ((max p (1 - p)) ^ 2 * (2 : ℝ) ^ t)) *
        (δ ^ 2 - p * (1 - p) / (2 : ℝ) ^ t) ^ 2 * (n : ℝ)) := by
  obtain ⟨f,hf,he,hc⟩ := clip hp0 hp1 Q
  let D := δ^2 - p*(1-p)/(2:ℝ)^t
  have hD : 0 < D := sub_pos.mpr hthreshold
  have hm : 0 < width p := hp0.trans_le (le_max_left _ _)
  let r := 4 * D / (width p)^2
  have hr : 0 ≤ r := by unfold r; positivity
  rw [← he]
  apply (pow_le_pow_iff_left₀ (div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity))
    (Real.exp_pos _).le (show (2:ℕ)^t ≠ 0 by positivity)).mp
  refine (cubeLower t f hf).trans ((amplify hp0 hp1 Q f hf hc hδ hgap r hr).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  change _ = (2:ℝ)^t * (-(2 / (width p ^ 2 * (2:ℝ)^t)) * D^2 * n)
  unfold r D
  field_simp
  <;> ring

lemma cubeSize90 (m : ℕ) : (2:ℝ)^(2+4*m) = 4 * ((4:ℝ)^m)^2 := by
  rw [pow_add,pow_mul,← pow_mul (4:ℝ) m,mul_comm m 2,pow_mul]
  norm_num

lemma coefficient90 (m : ℕ) :
    (2:ℝ)^(-12 * (m:ℤ)) / 729 ≤
      2 / (max (1/3:ℝ) (1-1/3) ^ 2 * 2^(2+4*m)) *
      ((1/(3*(4:ℝ)^m))^2 - 1/3*(1-1/3)/2^(2+4*m))^2 := by
  have e : (2:ℝ)^(-12 * (m:ℤ)) = (((4:ℝ)^m)^6)⁻¹ := by
    rw [neg_mul, zpow_neg,show (12:ℤ)*m = ((12*m:ℕ):ℤ) by omega,zpow_natCast,
      pow_mul,← pow_mul (4:ℝ) m,mul_comm m 6,pow_mul]
    norm_num
  rw [cubeSize90,e,max_eq_right (by norm_num : (1/3:ℝ) ≤ 1-1/3)]
  field_simp
  <;> norm_num

theorem solution :
    (∀ (q : ℕ) (p : ℝ), 0 < p → p < 1 → NonDyadic p →
      ∃ c : ℝ, 0 < c ∧ ∀ (s N : ℕ), 1 ≤ N → ∀ Q : Word s → Word N,
        (∀ i, InCircuitClass q (fun x => Q x i)) →
        overlap (samplerMass Q) (bernoulliProductMass p N) ≤ Real.exp (-c * N)) ∧
    (∀ (q s N : ℕ), 1 ≤ N → ∀ Q : Word s → Word N,
      (∀ i, InCircuitClass q (fun x => Q x i)) →
      overlap (samplerMass Q) (bernoulliProductMass (1/3) N) ≤
        Real.exp (-((2 : ℝ) ^ (-12 * (2 : ℤ) ^ q) / 729) * N)) := by
  constructor
  · intro q p hp hq hnd
    obtain ⟨δ,hd,hg⟩ := Gap86.separate hnd (2^q)
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (p*(1-p)/δ^2 + 1) (by norm_num : (1:ℝ) < 2)
    have ho : 0 < p*(1-p)/δ^2 := by
      have : 0 < 1-p := by linarith
      positivity
    have ht' : 1 ≤ t := by
      by_contra! h
      have : t = 0 := by omega
      rw [this,pow_zero] at ht
      linarith
    have hw : p*(1-p)/2^t < δ^2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [mul_comm (δ^2)]
      exact (div_lt_iff₀ (by positivity : 0 < δ^2)).mp (by linarith)
    refine ⟨2 / (max p (1-p)^2 * 2^t) * (δ^2-p*(1-p)/2^t)^2,?_,?_⟩
    · have : 0 < δ^2-p*(1-p)/2^t := sub_pos.mpr hw
      positivity
    · intro s n _ Q hQ
      rw [← neg_mul]
      exact amplification89 p hp hq t ht' δ hd s n Q
        (fun x d i => hg _ (Elim88.cubeRep q _ (hQ i) x d)) hw
  · intro q s n _ Q hQ
    let m := (2:ℕ)^q
    have hw : (1/3:ℝ)*(1-1/3)/2^(2+4*m) < (1/(3*4^m))^2 := by
      rw [cubeSize90]
      field_simp
      <;> norm_num
    refine (amplification89 (1/3) (by norm_num) (by norm_num) (2+4*m) (by omega)
      (1/(3*4^m)) (by positivity) s n Q
      (fun x d i => Gap86.gap m _ (Elim88.cubeRep q _ (hQ i) x d)) hw).trans ?_
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [neg_mul, neg_le_neg_iff]
    simpa [m] using coefficient90 m

end
