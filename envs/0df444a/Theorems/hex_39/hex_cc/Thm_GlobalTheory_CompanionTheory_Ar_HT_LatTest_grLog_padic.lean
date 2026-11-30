-- Prove2me | Theorems.hex_39.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_grLog_padic
-- name    : GlobalTheory.CompanionTheory.Ar.HT.LatTest.grLog_padic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:47:40.679797+00:00
-- url     : https://prove2.me/theorems/39cccb9b-6dd4-42c1-ab03-f1fdded0ba00
-- title:
--   Lat Test: gr Log padic
-- statement:
--   The Lat Test construction uses the gr Log padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L288-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L288-L295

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
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]

theorem GlobalTheory.CompanionTheory.Ar.HT.LatTest.grLog_padic (p : ℕ) [Fact p.Prime] {n : ℕ} (i : Fin n) :
    grLog (Valued.v : Valuation ℂ_[p] NNReal)
      (Submodule.span 𝓞_ℂ_[p] (Set.range fun j => (p : ℂ_[p]) • Pi.basisFun ℂ_[p] (Fin n) j))
      (Pi.basisFun ℂ_[p] (Fin n)) i = Real.log p := by sorry
