-- Prove2me | Theorems.hex_03.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_gauss_two
-- name    : GlobalTheory.CompanionTheory.Ar.HT.LatTest.gauss_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:56:51.982803+00:00
-- url     : https://prove2.me/theorems/03f128ce-8dc6-455e-acb9-0a1985c73d44
-- title:
--   Lat Test: gauss two
-- statement:
--   The Lat Test construction uses the gauss two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L376-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L376-L386

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.LatTest.gauss_two [IsCyclotomicExtension {4} ℚ E] (σ : E →+* ℂ_[2]) :
    diffAbs (Valued.v : Valuation ℂ_[2] NNReal) σ = 1 / 2 ∧
      eigSub (A := 𝓞_ℂ_[2]) (LatBasic.regAct ℂ_[2] E) σ (Submodule.span _
          (Set.range (Algebra.TensorProduct.basis ℂ_[2] (RingOfIntegers.basis E)))) ≠
        eigQuot (LatBasic.regAct ℂ_[2] E) σ (Submodule.span _
          (Set.range (Algebra.TensorProduct.basis ℂ_[2] (RingOfIntegers.basis E)))) := by sorry
