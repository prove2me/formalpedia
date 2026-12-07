-- Prove2me | Theorems.hex_10.hex_51.Thm_PositivityTheory_PfDRL_isRayL_sum
-- name    : PositivityTheory.PfDRL.isRayL_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:17.004937+00:00
-- url     : https://prove2.me/theorems/1051b96b-0922-557b-9e2e-4a7c38b84770
-- title:
--   Pf DRL: is Ray L sum
-- statement:
--   The Pf DRL construction uses the is Ray L sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeligneRibet/NotDvdAbsNorm.lean#L87-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeligneRibet/NotDvdAbsNorm.lean#L87-L118

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_11.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedSumDecompositionDenominatorsStatement
import Definitions.hex_1f.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassParametrizationExistsStatement
import Definitions.hex_c2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimeNotDividingCoprimeIdealNormStatement
import Definitions.hex_6d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLargePrimeInRayClassStatement
import Definitions.hex_c4.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsNormModEqOfRayRelPowModStatement
import Definitions.hex_2e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayRelAntitoneModulusAndPowModStatement
import Definitions.hex_fa.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeSeriesSpecialValueRationalStatement
import Definitions.hex_40.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZetaSpecialValueDenominatorBoundStatement
import Definitions.hex_f1.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassPartialZetaIntegralityStatement
import Definitions.hex_48.hex_96.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeligneRibet_WeightedSummability_WeightedSummable
import Definitions.hex_e2.hex_7b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeligneRibet_NotDvdAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open PositivityTheory PositivityTheory.PfDRL

theorem PositivityTheory.PfDRL.isRayL_sum {F : Type} [Field F] [NumberField F] {𝔣 : Ideal (𝓞 F)} {S : Finset (Ideal (𝓞 F))}
    (hS : ∀ a ∈ S, CoprimeTo F 𝔣 a) (hd : ∀ a ∈ S, ∀ b ∈ S, RayRel F 𝔣 a b → a = b)
    (hc : ∀ I, CoprimeTo F 𝔣 I → ∃ a ∈ S, RayRel F 𝔣 I a) {Z : S → ℂ → ℂ} (hZ : ∀ c, IsRayZeta 𝔣 c.1 (Z c))
    {ε : Ideal (𝓞 F) → ℚ} (hε : IsRayFun 𝔣 ε) :
    IsRayL 𝔣 ε (fun s => ∑ c : S, (ε c.1 : ℂ) * Z c s) := by sorry
