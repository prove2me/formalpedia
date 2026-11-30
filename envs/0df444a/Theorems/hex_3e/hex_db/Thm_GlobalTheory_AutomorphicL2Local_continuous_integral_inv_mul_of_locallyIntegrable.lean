-- Prove2me | Theorems.hex_3e.hex_db.Thm_GlobalTheory_AutomorphicL2Local_continuous_integral_inv_mul_of_locallyIntegrable
-- name    : GlobalTheory.AutomorphicL2Local.continuous_integral_inv_mul_of_locallyIntegrable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:06:15.779389+00:00
-- url     : https://prove2.me/theorems/3edbbefb-0364-53c5-b605-1ff296910c8c
-- title:
--   Automorphic L2 Local: continuous integral inv mul of locally Integrable
-- statement:
--   The Automorphic L2 Local construction uses the continuous integral inv mul of locally Integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousIntegralInvMulOfLocallyIntegrable.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousIntegralInvMulOfLocallyIntegrable.lean#L10-L33

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpLiftL2DiscreteQuotientOnCompact
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary
open scoped Pointwise Topology
open GlobalTheory GlobalTheory.AutomorphicL2Local

theorem GlobalTheory.AutomorphicL2Local.continuous_integral_inv_mul_of_locallyIntegrable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} {f φ : G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hφ : LocallyIntegrable φ μ) :
    (∀ x, Integrable (fun y => f (x⁻¹ * y) * φ y) μ) ∧ Continuous fun x => ∫ y, f (x⁻¹ * y) * φ y ∂μ := by sorry
