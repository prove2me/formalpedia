-- Prove2me | solution 1 for MounirSy.DihedralDifferenceSupremum
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-19T14:15:03.075373+00:00
-- url     : https://prove2.me/submissions/af1d3468-6e56-431a-9a92-8699c79d0401

/-
The sharp difference characteristic of finite dihedral groups
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

Banakh and Gavrylkiv, Difference bases in dihedral groups, Question 10.
See DihedralBases.Full, delta, characteristic, upper, lower and question10.
The integer construction is in blocks. The modulus transfer is in transfer.
The Singer construction is included from Mounir Sy's note 011.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.Order.Field

/-! # I. Difference bases and integer patterns -/

open Finset DihedralGroup
noncomputable section
namespace DihedralBases

/-- Differences in the dihedral group, with both endpoints in the same set. -/
def Full {n : ℕ} (A : Finset (DihedralGroup n)) : Prop :=
  ∀ g, ∃ a ∈ A, ∃ b ∈ A, g = a * b⁻¹

def Small (n : ℕ) : Prop :=
  ∃ A : Finset (DihedralGroup n), Full A ∧ 11 * A.card^2 ≤ 64 * n

def Dist (A : Finset ℤ) (x : ℤ) : Prop := ∃ a ∈ A, ∃ b ∈ A, x = a - b

/-- The two intervals needed before multiplication by a cyclic difference basis. -/
def Pattern (k h : ℕ) : Prop :=
  ∃ U V : Finset ℤ, U.card + V.card ≤ k ∧
    (∀ x : ℤ, 0 ≤ x → x < 2*(h:ℤ) → ∃ u ∈ U, ∃ v ∈ V, x = u + v) ∧
    (∀ x : ℤ, 0 ≤ x → x ≤ h → Dist U x ∨ Dist V x)

lemma short (b : ℕ) (hb : 0 < b) : Pattern (b+2) b := by
  let V := Ico (0:ℤ) (b:ℤ)
  refine ⟨{0,(b:ℤ)}, V, ?_, ?_, ?_⟩
  · have hk : V.card = b := by simp [V]
    have := card_insert_le (0:ℤ) {(b:ℤ)}
    rw [card_singleton] at this
    omega
  · intro x lo hi
    by_cases h : x < b
    · exact ⟨0,by simp,x,mem_Ico.mpr ⟨lo,h⟩,by omega⟩
    · exact ⟨b,by simp,x-b,mem_Ico.mpr (by omega),by omega⟩
  · intro x lo hi
    by_cases h : x = b
    · exact Or.inl ⟨b,by simp,0,by simp,by omega⟩
    · exact Or.inr ⟨x,mem_Ico.mpr (by omega),0,mem_Ico.mpr (by omega),by omega⟩

lemma trivial_order : Small 1 := by
  refine ⟨{r 0,sr 0}, ?_, ?_⟩
  · rintro (x|x)
    · have hx : x = 0 := Subsingleton.elim _ _
      exact ⟨r 0,by simp,r 0,by simp,by simp [hx]⟩
    · have hx : x = 0 := Subsingleton.elim _ _
      exact ⟨sr 0,by simp,r 0,by simp,by simp [hx]⟩
  · have h := card_insert_le (r (0 : ZMod 1)) {sr 0}
    rw [card_singleton] at h
    exact (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left h 2)).trans (by decide)

end DihedralBases
end

open Finset DihedralGroup
noncomputable section
namespace DihedralBases

/-- Two blocks on one side, a progression with a short terminal block on the other. -/
theorem blocks (b l : ℕ) (hb : 2 ≤ b) (hl : 1 ≤ l) :
    Pattern (3*b+l-1) ((l+2)*b-3) := by
  let B := (b:ℤ)
  let L := (l:ℤ)
  let M := L*B
  let H := M+2*B-3
  have b2 : 2 ≤ B := by unfold B; omega
  have l1 : 1 ≤ L := by unfold L; omega
  have mb : B ≤ M := by unfold M; nlinarith
  have hh : (((l+2)*b-3:ℕ):ℤ) = H := by
    have : 3 ≤ (l+2)*b := by nlinarith
    rw [Nat.cast_sub this]
    simp only [H,M,L,B,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  let U := Ico (0:ℤ) B ∪ Ico H (H+B)
  let V := insert (0:ℤ)
    (((Ico (1:ℤ) L).image fun i => i*B-1) ∪ Ico (M-1) (M+B-2))
  have leftU (a : ℤ) (ha : 0 ≤ a) (aa : a < B) : a ∈ U :=
    mem_union_left _ (mem_Ico.mpr ⟨ha,aa⟩)
  have rightU (a : ℤ) (ha : 0 ≤ a) (aa : a < B) : H+a ∈ U :=
    mem_union_right _ (mem_Ico.mpr (by omega))
  have zero : 0 ∈ V := mem_insert_self _ _
  have finalV (a : ℤ) (ha : M-1 ≤ a) (aa : a < M+B-2) : a ∈ V :=
    mem_insert_of_mem (mem_union_right _ (mem_Ico.mpr ⟨ha,aa⟩))
  have prog (i : ℤ) (hi : 1 ≤ i) (ii : i ≤ L) : i*B-1 ∈ V := by
    by_cases e : i=L
    · subst i
      apply finalV <;> unfold M <;> omega
    exact mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨i,mem_Ico.mpr (by omega),rfl⟩))
  have qr (x : ℤ) : ∃ j a, x = j*B+a ∧ 0 ≤ a ∧ a < B := by
    exact ⟨x/B,x%B,(Int.ediv_mul_add_emod x B).symm,Int.emod_nonneg _ (by omega),
      Int.emod_lt_of_pos _ (by omega)⟩
  have cross (x : ℤ) (hx : 0 ≤ x) (xx : x < H) :
      ∃ a : ℤ, 0 ≤ a ∧ a < B ∧ ∃ v ∈ V, x = a+v := by
    by_cases sm : x < B
    · exact ⟨x,hx,sm,0,zero,by omega⟩
    by_cases top : M-1 ≤ x
    · let v := min x (M+B-3)
      have hv : v ∈ V := finalV _ (by unfold v; omega) (by unfold v; omega)
      unfold H at xx
      exact ⟨x-v,by unfold v; omega,by unfold v; omega,v,hv,by omega⟩
    obtain ⟨j,a,e,ha,aa⟩ := qr (x+1)
    have hj : 1 ≤ j := by
      by_contra! bad
      have := mul_nonpos_of_nonpos_of_nonneg (show j ≤ 0 by omega) (show 0 ≤ B by omega)
      omega
    have jj : j ≤ L := by
      by_contra! bad
      have : M ≤ j*B := mul_le_mul_of_nonneg_right bad.le (by omega)
      omega
    exact ⟨a,ha,aa,_,prog j hj jj,by omega⟩
  refine ⟨U,V,?_,?_,?_⟩
  · have cu : (U.card:ℤ) ≤ 2*B := by
      have hu := card_union_le (Ico (0:ℤ) B) (Ico H (H+B))
      unfold U
      rw [Int.card_Ico,Int.card_Ico] at hu
      omega
    have cv : (V.card:ℤ) ≤ L+B-1 := by
      let P := (Ico (1:ℤ) L).image fun i => i*B-1
      have h1 := card_insert_le (0:ℤ) (P ∪ Ico (M-1) (M+B-2))
      have h2 := card_union_le P (Ico (M-1) (M+B-2))
      have h3 : P.card ≤ (Ico (1:ℤ) L).card := card_image_le
      rw [Int.card_Ico] at h2 h3
      change ((insert (0:ℤ) (P ∪ Ico (M-1) (M+B-2))).card:ℤ) ≤ _
      omega
    unfold B L at *
    omega
  · intro x hx xx
    rw [hh] at xx
    by_cases hx' : x < H
    · obtain ⟨a,ha,aa,v,hv,e⟩ := cross x hx hx'
      exact ⟨_,leftU a ha aa,v,hv,e⟩
    obtain ⟨a,ha,aa,v,hv,e⟩ := cross (x-H) (by omega) (by omega)
    exact ⟨_,rightU a ha aa,v,hv,by omega⟩
  · intro x hx xx
    rw [hh] at xx
    by_cases late : H-B < x
    · exact Or.inl ⟨_,rightU 0 (by omega) (by omega),_,
        leftU (H-x) (by omega) (by omega),by omega⟩
    right
    by_cases top : M-1 ≤ x
    · unfold H at late
      exact ⟨_,finalV x top (by omega),0,zero,by omega⟩
    obtain ⟨j,a,e,ha,aa⟩ := qr x
    have hj : 0 ≤ j := by
      by_contra! bad
      have := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) (show 0 ≤ B by omega)
      omega
    have jj : j < L := by
      by_contra! bad
      have : M ≤ j*B := mul_le_mul_of_nonneg_right bad (by omega)
      omega
    by_cases high : a = B-1
    · exact ⟨_,prog (j+1) (by omega) (by omega),0,zero,by rw [add_mul,one_mul]; omega⟩
    refine ⟨_,finalV (M-1+a) (by omega) (by omega),_,prog (L-j) (by omega) (by omega),?_⟩
    unfold M
    rw [sub_mul]
    omega
end DihedralBases
end

/-! # II. The Singer construction in a cyclic group -/

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace CyclicBasis

/-- Integer marks whose differences meet every class. -/
def Full (m : ℕ) (A : Finset ℤ) : Prop :=
  ∀ x : ℤ, ∃ a ∈ A, ∃ b ∈ A, x ≡ a - b [ZMOD (m : ℤ)]

def joinMarks (m : ℕ) (A B : Finset ℤ) :=
  (A ×ˢ B).image (fun p => p.1 + (m : ℤ) * p.2)

lemma size_join (m) (A B) : (joinMarks m A B).card ≤ A.card * B.card :=
  card_image_le.trans_eq (card_product _ _)

lemma pair_join {A B : Finset ℤ} {x y : ℤ} (m : ℕ)
    (h : ∃ a ∈ A, ∃ b ∈ A, x = a-b) (j : ∃ a ∈ B, ∃ b ∈ B, y = a-b) :
    ∃ a ∈ joinMarks m A B, ∃ b ∈ joinMarks m A B, x + m*y = a-b := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  obtain ⟨c,hc,d,hd,rfl⟩ := j
  refine ⟨_,mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩,
    _,mem_image.mpr ⟨(b,d),mem_product.mpr ⟨hb,hd⟩,rfl⟩, ?_⟩
  dsimp
  ring
end CyclicBasis
end
open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace CyclicBasis

open Polynomial

def period (q : ℕ) := q^2+q+1

lemma period_pos (q) : 0 < period q := Nat.succ_pos _

/-- The equation for a trace-zero element after division by that element. -/
lemma trace_root {K : Type} [Field K] {q : ℕ} (hq : 2 ≤ q) {x : K} (hx : x ≠ 0)
    (h : x+x^q+(x^q)^q = 0) : 1+x^(q-1)+(x^(q-1))^(q+1) = 0 := by
  apply mul_right_cancel₀ hx
  rw [add_mul, add_mul, one_mul,zero_mul,← pow_succ,← pow_mul,← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ q),show (q-1)*(q+1)+1=q*q by
      have he : q-1+1=q := by omega
      nlinarith, pow_mul]
  exact h

lemma root_bound {K : Type} [Field K] [DecidableEq K] (w : Kˣ) {m q : ℕ}
    (hw : orderOf w = m) :
    ((range m).filter fun i =>
      (1 : K) + (w : K)^i + ((w : K)^i)^(q+1) = 0).card ≤ q+1 := by
  classical
  let P : K[X] := 1+X+X^(q+1)
  have hp : P ≠ 0 := by
    intro he
    have := congrArg (eval (0:K)) he
    simp [P] at this
  have deg : P.natDegree ≤ q+1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      simp
    · simp
  apply le_trans _ ((Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans deg))
  refine card_le_card_of_injOn (fun i => (w:K)^i) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hp]
    simpa [P] using (mem_filter.mp hi).2
  · intro i hi j hj e
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have he : w^i = w^j := Units.ext (by simpa using e)
    rwa [pow_inj_mod,hw,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] at he

theorem singer (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) :
    ∃ A : Finset ℤ, Full (period (p^k)) A ∧ A.card ≤ p^k+1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p (3*k)
  let q := p^k
  let m := period q
  have hm : 1 < m := by
    have : 0 < q := pow_pos hp.pos _
    unfold m period
    omega
  have hq : 2 ≤ q := hp.two_le.trans (Nat.le_self_pow hk.ne' p)
  have hK : Nat.card K = q^3 := by
    rw [GaloisField.card _ _ (by omega),Nat.mul_comm,pow_mul]
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=Kˣ)
  have ord : orderOf g = (q-1)*m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,hK]
    unfold m period
    have := Nat.sub_add_cancel (show 1 ≤ q by omega)
    have e : q^3 = (q-1)*(q^2+q+1)+1 := by
      have a := congrArg (fun x : ℕ => x*(q^2+q+1)) this
      nlinarith
    omega
  let w := g^(q-1)
  have hw : orderOf w = m := by
    have h : orderOf g ≠ 0 := by rw [ord]; exact (Nat.mul_pos (by omega) (by omega)).ne'
    have hd : m ∣ orderOf g := by rw [ord]; exact dvd_mul_left _ _
    simpa only [ord,Nat.mul_div_cancel _ (by omega : 0 < m)] using orderOf_pow_orderOf_div h hd
  let S := (range m).filter fun i =>
    (1:K)+(w:K)^i+((w:K)^i)^(q+1)=0
  let A := S.image (fun n : ℕ => (n:ℤ))
  have memA (j : ℕ) (h : (g:K)^j + ((g:K)^j)^q + (((g:K)^j)^q)^q = 0) :
      ((j % m : ℕ):ℤ) ∈ A := by
    have e : w^(j%m) = w^j := by rw [pow_inj_mod,hw,Nat.mod_mod]
    have v : (w:K)^(j%m) = ((g:K)^j)^(q-1) := by
      rw [← Units.val_pow_eq_pow_val,e]
      simp only [w,Units.val_pow_eq_pow_val,← pow_mul,mul_comm]
    refine mem_image.mpr ⟨j%m,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩,rfl⟩
    rw [v]
    exact trace_root hq (pow_ne_zero _ (Units.ne_zero _)) h
  let : Fintype K := Fintype.ofFinite K
  let F := iterateFrobenius K p k
  have F3 (x : K) : F (F (F x)) = x := by
    change ((x^q)^q)^q = x
    rw [← pow_mul,← pow_mul,show q*(q*q)=q^3 by ring,← hK,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have cover (d : ℕ) (ld : 0 < d) (ud : d < m) :
      ∃ a ∈ A, ∃ b ∈ A, (d:ℤ) ≡ a-b [ZMOD (m:ℤ)] := by
    let c : K := (g:K)^d
    have hc : F c ≠ c := by
      intro eq
      change c^q = c at eq
      have he : c^(q-1) = 1 := by
        apply mul_right_cancel₀ (show c ≠ 0 from pow_ne_zero _ (Units.ne_zero _))
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q),eq,one_mul]
      have hu : w^d = 1 := by
        apply Units.ext
        simp only [w,Units.val_pow_eq_pow_val,Units.val_one,← pow_mul]
        rw [mul_comm (q-1) d,pow_mul]
        exact he
      have := orderOf_dvd_iff_pow_eq_one.mpr hu
      rw [hw] at this
      exact (not_le_of_gt ud) (Nat.le_of_dvd ld this)
    let y := F c - F (F c)
    have hy : y ≠ 0 := sub_ne_zero.mpr (fun e => hc (F.injective e.symm))
    obtain ⟨j,hj⟩ : Units.mk0 y hy ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      apply hg
    have e : (g:K)^j = y := by simpa using congrArg Units.val hj
    have h1 : F (F y) + F y + y = 0 := by
      simp only [y,map_sub,F3]
      ring
    have h2 : c*y + F (c*y) + F (F (c*y)) = 0 := by
      simp only [y,map_mul,map_sub,F3]
      ring
    have a := memA (d+j) (by rw [pow_add,e]; exact h2)
    have b := memA j (by rw [e]; change y+F y+F (F y)=0; linear_combination h1)
    refine ⟨_,a,_,b,?_⟩
    rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_add]
    have hleft : ((d:ℤ)+j)%m ≡ (d:ℤ)+j [ZMOD (m:ℤ)] := Int.emod_emod _ _
    have hright : (j:ℤ)%m ≡ j [ZMOD (m:ℤ)] := Int.emod_emod _ _
    simpa using (hleft.sub hright).symm
  refine ⟨A,?_,card_image_le.trans (root_bound w (q:=q) hw)⟩
  intro x
  let d := (x%(m:ℤ)).toNat
  have hp' : 0 < (m:ℤ) := by omega
  have ed : (d:ℤ) = x%m := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hd : d < m := by have := Int.emod_lt_of_pos x hp'; omega
  have eq : x ≡ (d:ℤ) [ZMOD (m:ℤ)] := by rw [ed]; exact (Int.emod_emod _ _).symm
  by_cases h : d = 0
  · obtain ⟨a,ha,_⟩ := cover 1 (by decide) hm
    exact ⟨a,ha,a,ha,by simpa [h] using eq⟩
  obtain ⟨a,ha,b,hb,hc⟩ := cover d (by omega) hd
  exact ⟨_,ha,_,hb,eq.trans hc⟩
end CyclicBasis
end

/-! # III. Transferring the patterns to the dihedral group -/

open Finset DihedralGroup
noncomputable section
namespace DihedralBases

lemma reverse {A : Finset ℤ} {x : ℤ} (h : Dist A x) : Dist A (-x) := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨_,hb,_,ha,by omega⟩

/-- The two types of quotients, using a centred integer for each rotation. -/
theorem of_intervals {n : ℕ} (hn : 0 < n) (R S : Finset ℤ)
    (hs : 11*(R.card+S.card)^2 ≤ 64*n)
    (rot : ∀ x : ℤ, 0 ≤ x → 2*x ≤ n → Dist R x ∨ Dist S x)
    (ref : ∀ x : ℤ, 0 ≤ x → x < n → ∃ a ∈ R, ∃ b ∈ S, x = a-b) : Small n := by
  let : NeZero n := ⟨hn.ne'⟩
  let A := R.image (fun a : ℤ => r (a : ZMod n)) ∪ S.image (fun b : ℤ => sr (b : ZMod n))
  have left (a : ℤ) (ha : a ∈ R) : r (a : ZMod n) ∈ A :=
    mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩)
  have right (b : ℤ) (hb : b ∈ S) : sr (b : ZMod n) ∈ A :=
    mem_union_right _ (mem_image.mpr ⟨b,hb,rfl⟩)
  have size : A.card ≤ R.card+S.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine ⟨A,?_,(Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left size 2)).trans hs⟩
  rintro (i|i)
  · obtain ⟨x,hx,h⟩ : ∃ x : ℤ, (x:ZMod n) = i ∧ (Dist R x ∨ Dist S x) := by
      have hi := i.val_lt
      by_cases lo : 2*i.val ≤ n
      · exact ⟨i.val,by simp,rot _ (by omega) (by omega)⟩
      refine ⟨-((n:ℤ)-i.val),by simp,?_⟩
      exact (rot ((n:ℤ)-i.val) (by omega) (by omega)).imp reverse reverse
    rcases h with ⟨a,ha,b,hb,e⟩ | ⟨a,ha,b,hb,e⟩
    · exact ⟨_,left a ha,_,left b hb,by rw [← hx,e]; simp [sub_eq_add_neg]⟩
    · exact ⟨_,right b hb,_,right a ha,by rw [← hx,e]; simp⟩
  · let x : ℤ := (-i).val
    have hi := (-i).val_lt
    obtain ⟨a,ha,b,hb,e⟩ := ref x (by unfold x; omega) (by unfold x; omega)
    have eq : i = ((b:ZMod n)-(a:ZMod n)) := by
      have hx : (x:ZMod n) = -i := by simp [x]
      rw [e,Int.cast_sub] at hx
      simpa using (congrArg Neg.neg hx).symm
    exact ⟨_,left a ha,_,right b hb,by simp only [inv_sr,r_mul_sr,eq]⟩

/-- A residue representative for the two low digits, with strict range control. -/
lemma digits {m d : ℕ} (hm : 0 < m) {F : Finset ℤ} (hf : CyclicBasis.Full m F)
    (hs : F.card ≤ d) :
    ∃ D : Finset ℤ, D.card ≤ d ∧
      ∀ x t : ℤ, 0 ≤ x → x ≤ (m:ℤ)*t → ∃ z : ℤ, 0 ≤ z ∧ z ≤ t ∧ Dist D (x-m*z) := by
  let D := F.image (fun a => a%(m:ℤ))
  refine ⟨D,card_image_le.trans hs,?_⟩
  intro x t lo hi
  obtain ⟨a,ha,b,hb,e⟩ := hf x
  have ea : a%(m:ℤ) ≡ a [ZMOD (m:ℤ)] := Int.emod_emod _ _
  have eb : b%(m:ℤ) ≡ b [ZMOD (m:ℤ)] := Int.emod_emod _ _
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp ((ea.sub eb).trans e.symm)
  have hp : (0:ℤ) < m := by omega
  have a0 := Int.emod_nonneg a hp.ne'
  have b0 := Int.emod_nonneg b hp.ne'
  have a1 := Int.emod_lt_of_pos a hp
  have b1 := Int.emod_lt_of_pos b hp
  refine ⟨z,?_,?_,_,mem_image.mpr ⟨a,ha,rfl⟩,_,mem_image.mpr ⟨b,hb,rfl⟩,by omega⟩
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hp.le
    omega
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show t+1 ≤ z by omega) hp.le
    rw [mul_add,mul_one] at this
    omega

end DihedralBases
end

open Finset DihedralGroup
noncomputable section
namespace DihedralBases

open CyclicBasis

/-- Lift the integer pattern with a cyclic difference basis in the low digit.
No divisibility between the group orders is required. -/
theorem transfer {m d n k h : ℕ} (hm : 0 < m) (hn : 0 < n)
    (pat : Pattern k h) (bas : ∃ F : Finset ℤ, CyclicBasis.Full m F ∧ F.card ≤ d)
    (left : 11*(k*d)^2 ≤ 64*n) (right : n ≤ (2*h-1)*m+1) : Small n := by
  obtain ⟨U,V,hk,cr,ro⟩ := pat
  obtain ⟨F,hf,fs⟩ := bas
  obtain ⟨D,hd,hD⟩ := digits hm hf fs
  let W := V.image (fun v => -v)
  have memW (v) (hv : v ∈ V) : -v ∈ W := mem_image.mpr ⟨v,hv,rfl⟩
  have sum : (joinMarks m D U).card + (joinMarks m D W).card ≤ k*d := by
    have hw : W.card ≤ V.card := card_image_le
    refine (Nat.add_le_add (size_join m D U) (size_join m D W)).trans ?_
    rw [← Nat.left_distrib,mul_comm k]
    exact Nat.mul_le_mul hd (le_trans (Nat.add_le_add_left hw _) hk)
  by_cases hz : h = 0
  · subst h
    have : n=1 := by simpa using Nat.le_antisymm (show n ≤ 1 by simpa using right) hn
    exact this.symm ▸ trivial_order
  have reach : (n:ℤ) ≤ (m:ℤ)*(2*h-1)+1 := by
    rw [mul_comm] at right
    have le : (n:ℤ) ≤ ((m*((2*h-1):ℕ)+1:ℕ):ℤ) := by exact_mod_cast right
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*h)] at le
    simpa using le
  refine of_intervals hn (joinMarks m D U) (joinMarks m D W)
    ((Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left sum 2)).trans left) ?_ ?_
  · intro x hx xx
    have top : x ≤ (m:ℤ)*h := by
      have hp : (1:ℤ) ≤ m := by omega
      linarith
    obtain ⟨z,hz,zz,low⟩ := hD x h hx top
    rcases ro z hz zz with hi | ⟨a,ha,b,hb,e⟩
    · have hh := pair_join (A:=D) (B:=U) (x:=x-m*z) (y:=z) m low hi
      rw [sub_add_cancel] at hh
      exact Or.inl hh
    · have hv : Dist W z := ⟨_,memW b hb,_,memW a ha,by omega⟩
      have hh := pair_join (A:=D) (B:=W) (x:=x-m*z) (y:=z) m low hv
      rw [sub_add_cancel] at hh
      exact Or.inr hh
  · intro x hx xx
    obtain ⟨z,hz,zz,a,ha,b,hb,e⟩ := hD x (2*h-1) hx (by omega)
    obtain ⟨u,hu,v,hv,ez⟩ := cr z hz (by omega)
    refine ⟨_,mem_image.mpr ⟨(a,u),mem_product.mpr ⟨ha,hu⟩,rfl⟩,
      _,mem_image.mpr ⟨(b,-v),mem_product.mpr ⟨hb,memW v hv⟩,rfl⟩,?_⟩
    dsimp
    rw [ez] at e
    linarith

theorem direct {n k h : ℕ} (hn : 0 < n) (pat : Pattern k h)
    (left : 11*k^2 ≤ 64*n) (right : n ≤ 2*h) : Small n := by
  have one : ∃ F : Finset ℤ, CyclicBasis.Full 1 F ∧ F.card ≤ 1 := by
    refine ⟨{0},?_,by simp⟩
    intro x
    exact ⟨0,by simp,0,by simp,by simp [Int.ModEq]⟩
  exact transfer (by decide) hn pat one (by simpa using left) (by omega)

end DihedralBases
end

/-! # IV. Covering all positive orders -/
open Finset DihedralGroup
noncomputable section
namespace DihedralBases

/-- Rounded width and half-span, indexed by the total cost. -/
def width (k : ℕ) := (k+6)/6
def height (k : ℕ) :=
  if k ≤ 6 then k-2 else (k+1-3*width k+2)*width k-3

theorem pattern (k : ℕ) (hk : 3 ≤ k) : Pattern k (height k) := by
  unfold height
  split
  · have h := short (k-2) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)] at h
  · have hb : 2 ≤ width k := by unfold width; omega
    have hl : 1 ≤ k+1-3*width k := by unfold width; omega
    have h := blocks (width k) (k+1-3*width k) hb hl
    rw [show 3*width k+(k+1-3*width k)-1=k by omega] at h
    exact h

/-- Successive admissible ranges meet up to the first Singer interval. -/
lemma consecutive {k : ℕ} (hk : 3 ≤ k) (hh : k < 120) :
    11*(k+1)^2 ≤ 64*(2*height k+1) := by
  by_cases ends : k < 9 ∨ 117 < k
  · have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 118 ∨ k = 119 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let b := width k
  have h1 : 6*b ≤ k+6 := by unfold b width; omega
  have h2 : k ≤ 6*b := by unfold b width; omega
  have h3 : 2 ≤ b := by omega
  have h4 : 2 ≤ k+1-3*b := by omega
  have h5 : 3 ≤ (k+1-3*b+2)*b := by nlinarith
  rw [height,if_neg (by omega : ¬ k ≤ 6)]
  change 11*(k+1)^2 ≤ 64*(2*((k+1-3*b+2)*b-3)+1)
  have a := Nat.sub_add_cancel (by omega : 3*b ≤ k+1)
  have e := congrArg (fun z => z*b) a
  have f := Nat.sub_add_cancel h5
  have mid : (k:ℤ) ≤ 117 := by omega
  have bound : (6*(b:ℤ)-k-3)^2 ≤ 9 := by
    have up : 6*(b:ℤ)-k-3 ≤ 3 := by omega
    have lo : -3 ≤ 6*(b:ℤ)-k-3 := by omega
    nlinarith
  have mid2 : 9 ≤ (k:ℤ) := by omega
  zify at e f ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr mid2) (sub_nonneg.mpr mid)]

theorem initial {n : ℕ} (hn : 0 < n) (hh : n < 2475) : Small n := by
  by_cases e : n = 1
  · exact e.symm ▸ trivial_order
  let k := Nat.sqrt (64*n/11)
  have k3 : 3 ≤ k := Nat.le_sqrt.mpr (by omega)
  have k120 : k < 120 := Nat.sqrt_lt.mpr (by omega)
  have lo : k^2 ≤ 64*n/11 := by rw [sq]; exact Nat.sqrt_le _
  have hi : 64*n/11 < (k+1)^2 := Nat.lt_succ_sqrt' _
  have hc := consecutive k3 k120
  exact direct hn (pattern k k3) (by omega) (by omega)

end DihedralBases
end

open Finset DihedralGroup
noncomputable section
namespace DihedralBases

open CyclicBasis

theorem singer_step {n : ℕ} (hn : 0 < n) (k p e : ℕ)
    (hk : 3 ≤ k) (hp : Nat.Prime p) (he : 0 < e)
    (lo : 11*(k*(p^e+1))^2 ≤ 64*n)
    (hi : n ≤ (2*height k-1)*period (p^e)+1) : Small n :=
  transfer (period_pos _) hn (pattern k hk) (singer p e hp he) lo hi

/-- A row (k,p,e) denotes the interval furnished by q = p^e.
The next row starts no later than one past the last covered order. -/
def chain : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | a, b, [] => decide (b < a)
  | a, b, (k,p,e)::rest =>
    decide (3 ≤ k ∧ Nat.Prime p ∧ 0 < e ∧ 11*(k*(p^e+1))^2 ≤ 64*a) &&
      chain ((2*height k-1)*period (p^e)+2) b rest

lemma chain_valid {a b n : ℕ} (hn : 0 < n) (ha : a ≤ n) (hb : n ≤ b)
    (rows : List (ℕ × ℕ × ℕ)) (hc : chain a b rows = true) : Small n := by
  induction rows generalizing a with
  | nil =>
    simp only [chain,decide_eq_true_eq] at hc
    omega
  | cons row rows ih =>
    obtain ⟨k,p,e⟩ := row
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hk,hp,he,hl⟩,hrest⟩ := hc
    by_cases hh : n ≤ (2*height k-1)*period (p^e)+1
    · exact singer_step hn k p e hk hp he (hl.trans (Nat.mul_le_mul_left _ ha)) hh
    exact ih (a:=(2*height k-1)*period (p^e)+2) (by omega) hrest

def middleRows : List (ℕ × ℕ × ℕ) :=
  [(10,11,1), (9,13,1), (11,11,1), (8,2,4),
   (10,13,1), (8,17,1), (5,29,1), (13,11,1),
   (9,17,1), (10,2,4), (9,19,1), (8,23,1),
   (10,19,1), (5,41,1), (13,2,4), (9,5,2),
   (9,3,3), (9,29,1), (9,31,1), (13,23,1),
   (10,2,5), (11,31,1), (10,37,1), (5,3,4)]

lemma middle_certificate : chain 2475 31710 middleRows = true := by decide +kernel

theorem middle {n : ℕ} (hn : 0 < n) (hh : n ≤ 31710) : Small n := by
  by_cases h : n < 2475
  · exact initial hn h
  exact chain_valid hn (by omega) hh _ middle_certificate

end DihedralBases
end

open Finset DihedralGroup
noncomputable section
namespace DihedralBases

open CyclicBasis

/-- The next cost is admissible by the time the current interval ends. -/
lemma overlap {j : ℕ} (lo : 13 ≤ j) (hi : j < 25) :
    363*(j+1)^2 ≤ 2048*(2*height j-1) := by
  interval_cases j <;> decide

lemma level {n i : ℕ} (hn : 0 < n) (hi : 5 ≤ i)
    (lo : 30*period (2^i) ≤ n) (up : n ≤ 120*period (2^i)) : Small n := by
  let q : ℕ := 2^i
  have hq : 32 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have diff : 32*(q+1)^2 ≤ 33*period q := by
    unfold period
    nlinarith [Nat.mul_le_mul_left q hq]
  let P (k : ℕ) := 13 ≤ k ∧ n ≤ (2*height k-1)*period q+1
  have last : P 25 := by
    have upper : n ≤ 120*period q := up
    change 13 ≤ 25 ∧ n ≤ 123*period q+1
    omega
  have ok : ∃ k, P k := ⟨_,last⟩
  let k := Nat.find ok
  obtain ⟨hk,hend⟩ : P k := Nat.find_spec ok
  have small : k ≤ 25 := Nat.find_min' ok last
  have price : 363*k^2*period q ≤ 2048*n := by
    by_cases e : k=13
    · have start : 30*period q ≤ n := lo
      rw [e]
      omega
    let j := k-1
    have hj : 13 ≤ j := by unfold j; omega
    have pred : j+1=k := by unfold j; omega
    have miss : ¬ P j := Nat.find_min ok (show j < k by omega)
    have prev : (2*height j-1)*period q+1 < n := lt_of_not_ge (fun le => miss ⟨hj,le⟩)
    have h := Nat.mul_le_mul_right (period q) (overlap hj (by omega))
    rw [pred,Nat.mul_assoc 2048] at h
    omega
  refine singer_step hn k 2 i (by omega) Nat.prime_two (by omega) ?_ hend
  change 11*(k*(q+1))^2 ≤ 64*n
  nlinarith only [price,Nat.mul_le_mul_left (11*k^2) diff]

lemma through {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : 5 ≤ i)
    (up : n ≤ 120*period (2^i)) : Small n := by
  induction i, hi using Nat.le_induction with
  | base =>
    by_cases small : n ≤ 31710
    · exact middle hn small
    exact level hn (by decide : 5 ≤ 5) (by change 31710 ≤ n; omega) up
  | succ i hi ih =>
    by_cases prev : n ≤ 120*period (2^i)
    · exact ih prev
    apply level hn (i:=i+1) (by omega) _ up
    rw [pow_succ]
    refine le_trans ?_ (le_of_not_ge prev)
    unfold period
    generalize 2^i = y
    nlinarith

/-- The universal upper bound, in squared form. -/
theorem upper (n : ℕ) (hn : 0 < n) : Small n := by
  have lt : n+5 < 2^(n+5) := Nat.lt_two_pow_self
  exact through hn (n+5) (by omega) (by unfold period; omega)

end DihedralBases
end

/-! # V. The lower bound in the group of order 22 -/

open Finset DihedralGroup
noncomputable section
namespace DihedralBases

abbrev E := ZMod 11

/-- All residues occur as a difference across the two parts and also within them. -/
def Covers (R S : Finset E) : Prop :=
  (∀ t, ∃ a ∈ R, ∃ b ∈ S, a-b = t) ∧
  (∀ t, (∃ a ∈ R, ∃ b ∈ R, a-b = t) ∨ (∃ a ∈ S, ∃ b ∈ S, a-b = t))

def residues : List E := (List.range 11).map (fun i : ℕ => (i : E))

lemma all_residues (x : E) : x ∈ residues := by
  exact List.mem_map.mpr ⟨x.val,List.mem_range.mpr x.val_lt,ZMod.natCast_zmod_val _⟩

def hit (R S : List E) (t : E) : Bool :=
  R.any fun x => S.any fun y => decide (x-y=t)

lemma hit_of {R S : List E} {t : E}
    (h : ∃ a ∈ R.toFinset, ∃ b ∈ S.toFinset, a-b=t) : hit R S t = true := by
  simpa [hit] using h

def both (a b c : E) : Bool :=
  let R := [0,1,a]
  let S := [0,1,b,c]
  (residues.all (hit R S)) && (residues.all fun t => hit R R t || hit S S t)

set_option maxHeartbeats 1200000 in
lemma reject : (residues.all fun a => residues.all fun b =>
    residues.all fun c => !(both a b c)) = true := by decide +kernel

lemma check_eleven (a b c : E) : ¬ Covers {0,1,a} {0,1,b,c} := by
  intro h
  have ha := List.all_eq_true.mp reject a (all_residues _)
  have hb := List.all_eq_true.mp ha b (all_residues _)
  have hc := List.all_eq_true.mp hb c (all_residues _)
  have ok : both a b c = true := by
    unfold both
    rw [Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
    · intro t _
      apply hit_of
      simpa using h.1 t
    · intro t _
      rw [Bool.or_eq_true]
      rcases h.2 t with l|r
      · exact Or.inl (hit_of (by simpa using l))
      · exact Or.inr (hit_of (by simpa using r))
  simp [ok] at hc
end DihedralBases
end

open Finset DihedralGroup
noncomputable section
namespace DihedralBases

local instance prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

lemma swap {R S : Finset E} (h : Covers R S) : Covers S R := by
  constructor
  · intro t
    obtain ⟨a,ha,b,hb,e⟩ := h.1 (-t)
    exact ⟨_,hb,_,ha,by simpa using congrArg Neg.neg e⟩
  · exact fun t => (h.2 t).symm

lemma affine {R S : Finset E} (h : Covers R S) (u v z : E) (hz : z ≠ 0) :
    Covers (R.image (fun x => (x-u)*z)) (S.image (fun x => (x-v)*z)) := by
  constructor
  · intro t
    obtain ⟨a,ha,b,hb,e⟩ := h.1 (t/z+u-v)
    refine ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,_,mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
    rw [← sub_mul,show a-u-(b-v)=a-b-u+v by ring,e]
    convert div_mul_cancel₀ t hz using 2
    ring
  · intro t
    rcases h.2 (t/z) with ⟨a,ha,b,hb,e⟩ | ⟨a,ha,b,hb,e⟩
    · left
      exact ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,_,mem_image.mpr ⟨b,hb,rfl⟩,by
        rw [← sub_mul,sub_sub_sub_cancel_right,e,div_mul_cancel₀ t hz]⟩
    · right
      exact ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,_,mem_image.mpr ⟨b,hb,rfl⟩,by
        rw [← sub_mul,sub_sub_sub_cancel_right,e,div_mul_cancel₀ t hz]⟩

/-- Twelve cross differences occupy eleven classes. Normalizing a collision
puts 0 and 1 in both sets. -/
lemma impossible {R S : Finset E} (h : Covers R S) (hr : R.card = 3) (hs : S.card = 4) :
    False := by
  have lt : (univ : Finset E).card < (R ×ˢ S).card := by simp [E,ZMod.card,hr,hs]
  obtain ⟨⟨x,u⟩,a,⟨y,v⟩,b,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    lt (f:=fun p => p.1-p.2) (by intro z _; exact mem_univ _)
  obtain ⟨hx,hu⟩ := mem_product.mp a
  obtain ⟨hy,hv⟩ := mem_product.mp b
  change x-u=y-v at e
  have diff : v-u=y-x := by linear_combination e
  have hxy : y ≠ x := by
    intro eq
    have vu := sub_eq_zero.mp (show v-u=0 by rw [diff,eq,sub_self])
    exact ne (by rw [eq,vu])
  have hvu : v ≠ u := sub_ne_zero.mp (by rw [diff]; exact sub_ne_zero.mpr hxy)
  have hy' := mem_erase.mpr ⟨hxy,hy⟩
  have hv' := mem_erase.mpr ⟨hvu,hv⟩
  have cr : ((R.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem hy',card_erase_of_mem hx,hr]
  have cs : ((S.erase u).erase v).card = 2 := by
    rw [card_erase_of_mem hv',card_erase_of_mem hu,hs]
  obtain ⟨z,hz⟩ := card_eq_one.mp cr
  obtain ⟨w,t,_,hwt⟩ := card_eq_two.mp cs
  have re : R = {x,y,z} := by rw [← hz,insert_erase hy',insert_erase hx]
  have se : S = {u,v,w,t} := by rw [← hwt,insert_erase hv',insert_erase hu]
  have hn := sub_ne_zero.mpr hxy
  have H := affine h x u (y-x)⁻¹ (inv_ne_zero hn)
  simp only [re,se,image_insert,image_singleton,sub_self,zero_mul,diff,mul_inv_cancel₀ hn] at H
  exact check_eleven _ _ _ H

lemma cross_size {R S : Finset E} (h : Covers R S) : 11 ≤ R.card*S.card := by
  have sub : (univ : Finset E) ⊆ (R ×ˢ S).image (fun p => p.1-p.2) := by
    intro t _
    obtain ⟨a,ha,b,hb,rfl⟩ := h.1 t
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have bound := (card_le_card sub).trans card_image_le
  simpa [E,ZMod.card] using bound

lemma three {R S : Finset E} (h : Covers R S) (hs : R.card+S.card ≤ 7) :
    3 ≤ R.card := by
  have hp := cross_size h
  by_contra! bad
  have : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases this with e|e|e <;> rw [e] at hp <;> omega

theorem lower {A : Finset (DihedralGroup 11)} (ha : Full A) : 8 ≤ A.card := by
  let R : Finset E := univ.filter (fun i => r i ∈ A)
  let S : Finset E := univ.filter (fun i => sr i ∈ A)
  have mr (i : E) : i ∈ R ↔ r i ∈ A := by simp [R]
  have ms (i : E) : i ∈ S ↔ sr i ∈ A := by simp [S]
  have sets : Covers R S := by
    constructor
    · intro t
      obtain ⟨a,h,b,j,e⟩ := ha (sr (-t))
      cases a <;> cases b <;> simp at e
      · exact ⟨_,(mr _).mpr h,_,(ms _).mpr j,by simpa using (congrArg Neg.neg e).symm⟩
      · exact ⟨_,(mr _).mpr j,_,(ms _).mpr h,by simpa [sub_eq_add_neg] using
          (congrArg Neg.neg e).symm⟩
    · intro t
      obtain ⟨a,h,b,j,e⟩ := ha (r t)
      cases a <;> cases b <;> simp at e
      · exact Or.inl ⟨_,(mr _).mpr h,_,(mr _).mpr j,by simpa [sub_eq_add_neg] using e.symm⟩
      · exact Or.inr ⟨_,(ms _).mpr j,_,(ms _).mpr h,e.symm⟩
  have subset : R.image r ∪ S.image sr ⊆ A := by
    intro a hh
    rcases mem_union.mp hh with l|l
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp l
      exact (mr _).mp hx
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp l
      exact (ms _).mp hx
  have ds : Disjoint (R.image r) (S.image sr) := by
    refine disjoint_left.mpr ?_
    intro a h j
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    simp at j
  have size := card_le_card subset
  rw [card_union_of_disjoint ds,card_image_of_injective R (by intro x y h; simpa using h),
      card_image_of_injective S (by intro x y h; simpa using h)] at size
  by_contra! small
  have l := three sets (by omega)
  have h := three (swap sets) (by omega)
  by_cases e : R.card = 3
  · by_cases e' : S.card = 3
    · have hp := cross_size sets
      rw [e,e'] at hp
      omega
    exact impossible sets e (by omega)
  exact impossible (swap sets) (by omega) (by omega)

end DihedralBases
end

/-! # VI. The sharp constant -/
open Finset DihedralGroup
noncomputable section
namespace DihedralBases

def delta (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (DihedralGroup n), Full A ∧ A.card = k}

def characteristic (n : ℕ) : ℝ := (delta n : ℝ) / Real.sqrt (2*(n:ℝ))

lemma attained {n : ℕ} (hn : 0 < n) :
    ∃ A : Finset (DihedralGroup n), Full A ∧ A.card = delta n := by
  obtain ⟨A,h,_⟩ := upper n hn
  let S := {k : ℕ | ∃ B : Finset (DihedralGroup n), Full B ∧ B.card = k}
  have ht : S.Nonempty := ⟨A.card,A,h,rfl⟩
  exact Nat.sInf_mem ht

theorem squared {n : ℕ} (hn : 0 < n) : 11*(delta n)^2 ≤ 64*n := by
  obtain ⟨A,h,s⟩ := upper n hn
  have hm : delta n ≤ A.card := Nat.sInf_le ⟨A,h,rfl⟩
  exact (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left hm 2)).trans s

theorem exact_eleven : delta 11 = 8 := by
  obtain ⟨A,h,he⟩ := attained (by decide : 0 < 11)
  have le := lower h
  have up := squared (by decide : 0 < 11)
  by_contra! bad
  have := Nat.pow_le_pow_left (show 9 ≤ delta 11 by omega) 2
  omega

theorem bound {n : ℕ} (hn : 0 < n) : characteristic n ≤ 8 / Real.sqrt 22 := by
  unfold characteristic
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have sqr : 11*(delta n:ℝ)^2 ≤ 64*n := by exact_mod_cast squared hn
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  linarith

theorem maximum : IsGreatest {x : ℝ | ∃ n : ℕ, 0 < n ∧ characteristic n = x}
    (8 / Real.sqrt 22) := by
  constructor
  · exact ⟨11,by decide,by norm_num [characteristic,exact_eleven]⟩
  · rintro x ⟨n,hn,rfl⟩
    exact bound hn

/-- Banakh and Gavrylkiv, Question 10. -/
theorem question10 :
    sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ characteristic n = x} = characteristic 11 ∧
      characteristic 11 = 8 / Real.sqrt 22 := by
  have e : characteristic 11 = 8 / Real.sqrt 22 := by norm_num [characteristic,exact_eleven]
  exact ⟨maximum.csSup_eq.trans e.symm,e⟩

end DihedralBases
end

theorem solution :
    let δ (n : ℕ) := sInf {k : ℕ | ∃ A : Finset (DihedralGroup n),
      (∀ g, ∃ a ∈ A, ∃ b ∈ A, g = a * b⁻¹) ∧ A.card = k}
    let f (n : ℕ) := (δ n : ℝ) / Real.sqrt (2*(n:ℝ))
    sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ f n = x} = f 11 ∧ f 11 = 8 / Real.sqrt 22 := by
  exact DihedralBases.question10
