-- Prove2me | solution 1 for MayersUSQC.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:49:53.600213+00:00
-- url     : https://prove2.me/submissions/4117b45d-7c90-4241-83a4-333c50223057

import Mathlib
import Definitions.hex_83.hex_4e.Def_MayersUSQC_KeyStates

open MayersUSQC Matrix

private abbrev Bit := ZMod 2
private noncomputable def χ (b : Bit) : ℂ := if b = 0 then 1 else -1

private lemma bitCases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

private lemma chiAdd (x y : Bit) : χ (x + y) = χ x * χ y := by
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    simp [χ, CharTwo.add_eq_zero]

private lemma chiStar (x : Bit) : star (χ x) = χ x := by unfold χ; split <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma chiDot (x y : ι → Bit) : χ (x ⬝ᵥ y) = ∏ i, χ (x i * y i) := by
  unfold dotProduct
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chiAdd, ih]

private lemma orth (y : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) = if y = 0 then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  split
  · rename_i h
    simp [h, χ]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change y i ≠ 0 at hi
    simp_rw [chiDot]
    rw [← Fintype.prod_sum (fun j (b : Bit) => χ (b * y j))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv (fun b => χ (b * y i)), Fin.sum_univ_two]
    change χ (0 * y i) + χ (1 * y i) = 0
    simp [χ, hi]

private lemma delta (y z : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) * χ (x ⬝ᵥ z) =
      if y = z then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  have eq : y + z = 0 ↔ y = z := by simp [funext_iff, CharTwo.add_eq_zero]
  simp_rw [← chiAdd, ← dotProduct_add, orth, eq]

variable {r m : ℕ} (F : Matrix (Fin r) ι Bit) (K : Matrix (Fin m) ι Bit)
  (s : Fin r → Bit)

private lemma fiberFourier (k : Fin m → Bit) (z : ι → Bit) :
    ((Fintype.card (Fin r → Bit) : ℂ) * Fintype.card (Fin m → Bit)) *
      (∑ x ∈ consistentSK F K s k, χ (z ⬝ᵥ x)) =
    ∑ u : Fin r → Bit, ∑ w : Fin m → Bit,
      (χ (u ⬝ᵥ s) * χ (w ⬝ᵥ k)) *
        ∑ x : ι → Bit, χ (x ⬝ᵥ (u ᵥ* F + w ᵥ* K + z)) := by
  unfold consistentSK
  rw [Finset.sum_filter, Finset.mul_sum]
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2,u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r → Bit)))]
  apply Finset.sum_congr rfl
  intro x _
  have he (u : Fin r → Bit) (w : Fin m → Bit) :
      χ (u ⬝ᵥ s) * χ (w ⬝ᵥ k) * χ (x ⬝ᵥ (u ᵥ* F + w ᵥ* K + z)) =
        (χ (u ⬝ᵥ (F *ᵥ x)) * χ (u ⬝ᵥ s)) *
        (χ (w ⬝ᵥ (K *ᵥ x)) * χ (w ⬝ᵥ k)) * χ (z ⬝ᵥ x) := by
    rw [dotProduct_comm x, add_dotProduct, add_dotProduct, chiAdd, chiAdd,
      dotProduct_mulVec, dotProduct_mulVec]
    ring
  simp_rw [he, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, delta]
  by_cases hf : F *ᵥ x = s <;> by_cases hk : K *ᵥ x = k <;> simp [hf,hk]

private lemma fiberSame (k k' : Fin m → Bit) (z : ι → Bit) (hz : z ∉ kCombos F K) :
    ∑ x ∈ consistentSK F K s k, χ (z ⬝ᵥ x) =
    ∑ x ∈ consistentSK F K s k', χ (z ⬝ᵥ x) := by
  apply mul_left_cancel₀ (show (Fintype.card (Fin r → Bit) : ℂ) *
    Fintype.card (Fin m → Bit) ≠ 0 by simp [Bit, ZMod.card])
  rw [fiberFourier, fiberFourier]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w = 0
  · simp [hw]
  · have hn : u ᵥ* F + w ᵥ* K + z ≠ 0 :=
      fun h => hz ⟨u,w,hw,funext fun i => (CharTwo.add_eq_zero.mp (congrFun h i : (u ᵥ* F + w ᵥ* K) i + z i = 0)).symm⟩
    rw [orth, if_neg hn, mul_zero, mul_zero]

private lemma qubitChange (x y : Bit) (a : Bool) :
    qubitState x a y = ∑ b : Bit,
      χ (b*x) * ((Real.sqrt 2 : ℂ)⁻¹ * qubitState b (!a) y) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have h0 : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have h1 : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [h0, h1]
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    cases a <;> simp [qubitState, χ] <;> field_simp <;> ring_nf <;> simp [hs]

private noncomputable def coeff (a : ι → Bool) (φ : (ι → Bit) → ℂ) (b : ι → Bit) :=
  (∏ _i : ι, (Real.sqrt 2 : ℂ)⁻¹) * (star φ ⬝ᵥ bb84 b (conjBases a))

private lemma amplitude (a : ι → Bool) (φ : (ι → Bit) → ℂ) (x : ι → Bit) :
    star φ ⬝ᵥ bb84 x a = ∑ b : ι → Bit, coeff a φ b * χ (b ⬝ᵥ x) := by
  have hb (y : ι → Bit) : bb84 x a y = ∑ b : ι → Bit,
      χ (b ⬝ᵥ x) * ((∏ _i : ι, (Real.sqrt 2 : ℂ)⁻¹) * bb84 b (conjBases a) y) := by
    unfold bb84
    conv_lhs =>
      enter [2,i]
      rw [qubitChange]
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib, chiDot, conjBases]
  unfold dotProduct
  simp_rw [hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  unfold coeff dotProduct
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

private lemma expandState (k : Fin m → Bit) (a : ι → Bool) (φ : (ι → Bit) → ℂ) :
    expectation φ (rhoSK F K s k a) =
    ((consistentSK F K s k).card : ℂ)⁻¹ *
      ∑ b : ι → Bit, ∑ c : ι → Bit, (coeff a φ b * star (coeff a φ c)) *
        ∑ x ∈ consistentSK F K s k, χ ((b+c) ⬝ᵥ x) := by
  unfold expectation rhoSK
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  have he (x : ι → Bit) :
      star φ ⬝ᵥ (pureState (bb84 x a) *ᵥ φ) =
        ∑ b : ι → Bit, ∑ c : ι → Bit,
          coeff a φ b * star (coeff a φ c) * χ ((b+c) ⬝ᵥ x) := by
    rw [pureState, Matrix.vecMulVec_mulVec, dotProduct_smul, (show ∀ x y : ℂ, MulOpposite.op x • y = y*x from fun _ _ => rfl),
      Matrix.star_dotProduct (bb84 x a) φ, amplitude, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [star_mul, chiStar, add_dotProduct, chiAdd]
    ring
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

private lemma weightTriangle (b c h : ι → Bit) :
    hammingWt (b+c) ≤ hamDist b h + hamDist c h := by
  unfold hammingWt hamDist
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
    Pi.add_apply, ne_eq, CharTwo.add_eq_zero] at hi ⊢
  by_cases he : b i = h i
  · exact Or.inr (fun e => hi (he.trans e.symm))
  · exact Or.inl he

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {r m : ℕ}
    (F : Matrix (Fin r) ι (ZMod 2)) (K : Matrix (Fin m) ι (ZMod 2)) (s : Fin r → ZMod 2)
    (a : ι → Bool) (h : ι → ZMod 2) (φ : (ι → ZMod 2) → ℂ) (d : ℝ)
    (hssp : StrongSmallSphere φ (conjBases a) h d) (hdW : dWGe F K (2 * d))
    (k k' : Fin m → ZMod 2) :
    expectation φ (rhoSK F K s k a) = expectation φ (rhoSK F K s k' a) := by
  have vanish (b : ι → Bit) (hb : d ≤ (hamDist b h : ℝ)) : coeff a φ b = 0 := by
    unfold coeff
    rw [hssp b hb, mul_zero]
  rw [expandState, expandState]
  by_cases hd : 0 < d
  · have hz : (0 : ι → Bit) ∉ kCombos F K := by
      intro hzero
      have hle := hdW _ hzero
      simp [hammingWt] at hle
      linarith
    have hc := fiberSame F K s k k' 0 hz
    simp [χ] at hc
    rw [hc]
    congr 1
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases hb : d ≤ (hamDist b h : ℝ)
    · rw [vanish b hb, zero_mul, zero_mul, zero_mul]
    by_cases hc' : d ≤ (hamDist c h : ℝ)
    · simp [vanish c hc']
    have hout : b+c ∉ kCombos F K := by
      intro hmem
      have ht : (hammingWt (b+c) : ℝ) ≤ (hamDist b h : ℝ) + hamDist c h := by
        exact_mod_cast weightTriangle b c h
      linarith [hdW _ hmem]
    rw [fiberSame F K s k k' (b+c) hout]
  · have hall (b : ι → Bit) : coeff a φ b = 0 :=
      vanish b ((le_of_not_gt hd).trans (Nat.cast_nonneg _))
    simp [hall]
