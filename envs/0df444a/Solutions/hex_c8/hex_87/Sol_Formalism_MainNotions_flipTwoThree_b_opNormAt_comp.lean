-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_opNormAt_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:33:20.550704+00:00
-- url     : https://prove2.me/submissions/1eac52b5-aaac-4312-9aeb-e023df9ee735

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cf.hex_a7.Thm_Formalism_MainNotions_flipTwoThree_b_toEuc_mul
import Theorems.hex_2b.hex_3b.Thm_Formalism_MainNotions_flipTwoThree_matrix_mul_factor_through_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K]
    {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    {W κ : Type} [AddCommGroup W] [Module K W] [Fintype κ] [DecidableEq κ]
    {U μ : Type} [AddCommGroup U] [Module K U] [Fintype μ] [DecidableEq μ]
    (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (b' : Module.Basis κ K W)
    (X' : InfinitePlace K → Matrix κ κ ℂ) (b'' : Module.Basis μ K U) (X'' : InfinitePlace K → Matrix μ μ ℂ)
    (hX' : ∀ v, IsUnit (X' v).det) (v : InfinitePlace K) (φ : V →ₗ[K] W) (ψ : W →ₗ[K] U) :
    Formalism.HN.opNormAt b X b'' X'' v (ψ.comp φ) ≤ Formalism.HN.opNormAt b' X' b'' X'' v ψ * Formalism.HN.opNormAt b X b' X' v φ := by
  unfold Formalism.HN.opNormAt
  have h1 : (X'' v)⁻¹ * (LinearMap.toMatrix b b'' (ψ.comp φ)).map v.embedding * X v =
      ((X'' v)⁻¹ * (LinearMap.toMatrix b' b'' ψ).map v.embedding * X' v) *
        ((X' v)⁻¹ * (LinearMap.toMatrix b b' φ).map v.embedding * X v) := by
    rw [LinearMap.toMatrix_comp b b' b'', Matrix.map_mul]
    exact matrix_mul_factor_through_inv _ _ _ _ _ (Matrix.mul_nonsing_inv _ (hX' v))
  rw [h1, b_toEuc_mul]
  have h2 : ∀ (f : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ μ) (g : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ),
      LinearMap.toContinuousLinearMap (f.comp g) =
        (LinearMap.toContinuousLinearMap f).comp (LinearMap.toContinuousLinearMap g) := fun f g => rfl
  rw [h2]
  exact ContinuousLinearMap.opNorm_comp_le _ _
end Formalism.MainNotions.flipTwoThree
