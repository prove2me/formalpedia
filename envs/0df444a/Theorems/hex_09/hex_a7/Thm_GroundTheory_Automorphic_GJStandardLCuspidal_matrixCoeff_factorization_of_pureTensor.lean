-- Prove2me | Theorems.hex_09.hex_a7.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_matrixCoeff_factorization_of_pureTensor
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.matrixCoeff_factorization_of_pureTensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:29:49.22127+00:00
-- url     : https://prove2.me/theorems/09a74a4c-0e4d-5011-b427-8b8ef0cd170d
-- title:
--   GJStandard LCuspidal: matrix Coeff factorization of pure Tensor
-- statement:
--   The GJStandard LCuspidal construction uses the matrix Coeff factorization of pure Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L717-L763
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L717-L763

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open scoped Classical

theorem GroundTheory.Automorphic.GJStandardLCuspidal.matrixCoeff_factorization_of_pureTensor (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
    (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure] (a : D.toDecomposition.W₁)
    (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x) (ha : a ≠ 0) (hx0 : ∀ v, x v ≠ 0) :
    ∃ (ℓ : ∀ v, Module.Dual ℂ (D.finite.W v)) (fi : InfiniteAdelicGL K n → ℂ),
      (∀ v, ℓ v ∈ smoothVectors (Representation.dual (D.finite.π v))) ∧ (∀ v, ℓ v (x v) = 1) ∧
      (∀ v, x v ∈ fixedVectors (D.finite.π v) (integralGL (v.adicCompletion K) n) →
        ℓ v ∈ fixedVectors (Representation.dual (D.finite.π v)) (integralGL (v.adicCompletion K) n)) ∧
      (∀ g, Fc P D a x hx μ g = fi (GJStandardL.archComp K n g) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), Parabolic.matrixCoeff (F := v.adicCompletion K) (D.finite.π v) (x v) (ℓ v)
          (GJStandardL.localComp n v g)) ∧
      Fc P D a x hx μ 1 ≠ 0 := by sorry
