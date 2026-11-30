-- Prove2me | solution 1 for MassDataLevelSSteps.closure_val_preimage_eq_subgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:55:38.052324+00:00
-- url     : https://prove2.me/submissions/52687a81-f5a4-4dde-9e66-827ac73f59ff

import Mathlib
import Definitions.hex_67.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelLeMaximalCompact
import Definitions.hex_e8.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LocLevi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
namespace MassDataLevelSSteps
theorem _root_.solution {G : Type*} [Group G] (S V : Subgroup G) :
    Subgroup.closure (Subtype.val ⁻¹' (V : Set G) : Set S) = V.subgroupOf S := by
  rw [show (Subtype.val ⁻¹' (V : Set G) : Set S) = (V.subgroupOf S : Set S) from
    (Subgroup.coe_subgroupOf V S).symm, Subgroup.closure_eq]
end MassDataLevelSSteps
