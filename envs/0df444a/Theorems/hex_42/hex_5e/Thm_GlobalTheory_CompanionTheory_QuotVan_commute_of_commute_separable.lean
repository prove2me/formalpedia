-- Prove2me | Theorems.hex_42.hex_5e.Thm_GlobalTheory_CompanionTheory_QuotVan_commute_of_commute_separable
-- name    : GlobalTheory.CompanionTheory.QuotVan.commute_of_commute_separable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:43:10.439418+00:00
-- url     : https://prove2.me/theorems/425ed4ca-e5ba-56c5-b270-270d1e84897e
-- title:
--   Quot Van: commute of commute separable
-- statement:
--   The Quot Van construction uses the commute of commute separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsMulRightInvariantOfCenter.lean#L73-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsMulRightInvariantOfCenter.lean#L73-L95

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_a1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqSmulIntegralAvg
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_7b.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_KillingFormDiffCartanInvolution
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Theorems.hex_07.hex_7e.Thm_GlobalTheory_Tw_commute_of_commute_separable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ}
local notation "θc" => thetaR (starRingEnd ℂ) n

theorem GlobalTheory.CompanionTheory.QuotVan.commute_of_commute_separable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f a b : Module.End ℂ V) (hs : (LinearMap.charpoly f).Separable) (ha : Commute f a) (hb : Commute f b) :
    a * b = b * a := by sorry
