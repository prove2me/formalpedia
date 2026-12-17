-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P16.proposition3_15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T06:42:32.867479+00:00
-- url     : https://prove2.me/submissions/aa2b7375-da25-47be-aa14-394eaf996a86
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_13.hex_cd.Thm_QAlgorithms_Papers_Independent_Next46_P16_lemma2_1
import Theorems.hex_48.hex_52.Thm_QAlgorithms_Papers_Independent_Next46_P16_theorem3_12
import Definitions.hex_3e.hex_71.Def_QAlgorithms_Papers_Independent_Next46_P16
noncomputable section

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)



open scoped BigOperators ENNReal ComplexOrder

open QAlgorithms.Papers.Independent.Next46.P16

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P16.canonicalComplexCalculus

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P16.canonicalRealCalculus

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P16.canonicalRealNonUnitalCalculus

/- Reduction of Proposition 3.15 to Lemma 2.1 and Theorem 3.12.
The diagonal of the Schwartz form for T controls the squared norm of the
positive square root applied to every polynomial test vector. Self-adjointness
transfers this estimate to the vector forms of every image. -/
theorem solution (n : ℕ) (hn : 0 < n) (T : CanonicalOperator n)
    (hT : IsSchwartzOperator T) (hpos : T.IsPositive) :
    IsSchwartzOperator (CFC.sqrt T) := by
  have hp : 0 ≤ T := (ContinuousLinearMap.nonneg_iff_isPositive _).2 hpos
  let S := CFC.sqrt T
  have hs : S.adjoint = S :=
    ((ContinuousLinearMap.nonneg_iff_isPositive S).1 (CFC.sqrt_nonneg T)).isSelfAdjoint.adjoint_eq
  have hsq : S * S = T := CFC.sqrt_mul_sqrt_self T hp
  have energy (x : CanonicalHilbert n) : ‖S x‖ ^ 2 = ‖inner ℂ x (T x)‖ := by
    rw [← hsq, mul_apply_eq_comp]
    have e := ContinuousLinearMap.adjoint_inner_left S (S x) x
    rw [hs] at e
    rw [← e, inner_self_eq_norm_sq_to_K]
    simp
  have hr (v : CanonicalHilbert n) : IsSchwartzVector (S v) := by
    apply ((lemma2_1 n hn).1 (S v)).2
    intro a b
    obtain ⟨M,hM⟩ := hT a a b b
    refine ⟨Real.sqrt M * ‖v‖, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    let x := schwartzToHilbert (testAction a b f)
    have hx : ‖S x‖ ≤ Real.sqrt M := by
      apply Real.le_sqrt_of_sq_le
      rw [energy]
      exact hM ⟨f,f,hf,hf,rfl⟩
    have he := ContinuousLinearMap.adjoint_inner_left S v x
    rw [hs] at he
    change ‖inner ℂ x (S v)‖ ≤ _
    rw [← he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
  apply ((theorem3_12 n hn).1 S).2
  exact ⟨hr, by rw [hs]; exact hr⟩

end
