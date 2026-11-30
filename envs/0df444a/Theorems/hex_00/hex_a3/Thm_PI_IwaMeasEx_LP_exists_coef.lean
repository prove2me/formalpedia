-- Prove2me | Theorems.hex_00.hex_a3.Thm_PI_IwaMeasEx_LP_exists_coef
-- name    : PI.IwaMeasEx.LP.exists_coef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:26.017586+00:00
-- url     : https://prove2.me/theorems/00a3c70d-7fb2-5a6b-bee1-2abe95e8b27d
-- title:
--   LP: exists coef
-- statement:
--   The LP construction uses the exists coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqSmulOfSub.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqSmulOfSub.lean#L16-L38

import Definitions.hex_a9.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_TBlkEqTFMulProdTV
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.LP
open MeasureTheory MeasureTheory.Measure Topology Set NumberField
open scoped ENNReal NNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.AfT
variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem PI.IwaMeasEx.LP.exists_coef (H : Subgroup G) (hc : IsClosed (H : Set G)) {μ : Measure G} (hs : μ (H : Set G)ᶜ = 0)
    (hcpt : ∀ s : Set G, IsCompact s → μ s ≠ ⊤) (hi : ∀ h ∈ H, μ.map (fun x => h * x) = μ) :
    haveI : LocallyCompactSpace H := hc.locallyCompactSpace
    ∃ a : ℝ≥0, μ = a • (Measure.haar : Measure H).map Subtype.val := by sorry
