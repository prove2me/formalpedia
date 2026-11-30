-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.lubinTate_uniformizer_smul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:35:50.649164+00:00
-- url     : https://prove2.me/submissions/cff7fa22-8724-4550-a81c-cb46485a88ae

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Theorems.hex_72.hex_53.Thm_GroundTheory_LocalField_FormalGroup_lubinTate_smul_val
import Theorems.hex_c4.hex_9b.Thm_GroundTheory_LocalField_FormalGroup_lubinTateHom_self_uniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MvPowerSeries Topology Filter
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π} {f g : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f)
    (x : IdealPoint Ω (lubinTateFormalGroup hπ hf)) :
    (π • x).val = psEval f fun _ => x.val := by
  rw [lubinTate_smul_val, lubinTateHom_self_uniformizer]
end GroundTheory.LocalField.FormalGroup
