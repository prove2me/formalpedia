-- Prove2me | Theorems.hex_2b.hex_74.Thm_UpperTheory_V_Pa_Core_quotientRegularAt_of_quotient_free_over_powerSeries
-- name    : UpperTheory.V.Pa.Core.quotientRegularAt_of_quotient_free_over_powerSeries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:21:38.358304+00:00
-- url     : https://prove2.me/theorems/2b74fde1-4611-582e-94bc-c60940b9902c
-- title:
--   Core: quotient Regular At of quotient free over power Series
-- statement:
--   The Core construction uses the quotient Regular At of quotient free over power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/QuotientRegularAtOfQuotientFreeOverPowerSeries.lean#L9-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/QuotientRegularAtOfQuotientFreeOverPowerSeries.lean#L9-L55

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_50.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_KjMap
import Definitions.hex_ec.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegPS
import Mathlib
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegScal
import Definitions.hex_18.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_QuotientRegularAtOfQuotientFreeOverPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct

theorem UpperTheory.V.Pa.Core.quotientRegularAt_of_quotient_free_over_powerSeries :
    ∀ (Λ R σ : Type) [CommRing Λ] [IsLocalRing Λ] [CommRing R] [Fintype σ] (s : MvPowerSeries σ Λ →+* R) (M : Type) [AddCommGroup M] [Module R M] (a j r : ℕ) (e : (M ⧸ ((kjIdeal Λ σ (a + 1) j).map s • ⊤ : Submodule R M)) ≃+ (Fin r → MvPowerSeries σ Λ ⧸ kjIdeal Λ σ (a + 1) j)), (∀ z m, e (s z • m) = z • e m) → QRegAt M (fun a => s (MvPowerSeries.X a)) (((maximalIdeal Λ).map (s.comp MvPowerSeries.C)) ^ j) a := by sorry
