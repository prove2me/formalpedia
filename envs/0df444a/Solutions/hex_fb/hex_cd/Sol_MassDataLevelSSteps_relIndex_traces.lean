-- Prove2me | solution 1 for MassDataLevelSSteps.relIndex_traces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:08:33.824523+00:00
-- url     : https://prove2.me/submissions/397de938-6fea-4549-ad57-d280db032a74

import Mathlib
import Definitions.hex_67.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelLeMaximalCompact
import Definitions.hex_e8.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LocLevi
import Theorems.hex_f2.hex_d9.Thm_MassDataLevelSSteps_closure_val_preimage_eq_subgroupOf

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
theorem _root_.solution {G : Type*} [Group G] (S U K : Subgroup G) :
    (Subgroup.closure (Subtype.val ⁻¹' (U : Set G) : Set S)).relIndex
      (Subgroup.closure (Subtype.val ⁻¹' (K : Set G) : Set S)) = U.relIndex (K ⊓ S) := by
  rw [closure_val_preimage_eq_subgroupOf, closure_val_preimage_eq_subgroupOf, ← Subgroup.inf_subgroupOf_right K S,
    Subgroup.relIndex_subgroupOf inf_le_right]
end MassDataLevelSSteps
