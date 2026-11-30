-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.ord_shellPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:33:15.362683+00:00
-- url     : https://prove2.me/submissions/f6431664-73ae-451b-b41a-a9443f4d8cd3

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
import Theorems.hex_58.hex_e8.Thm_GroundTheory_LocalField_unitsModRep_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.KernelCondition PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
open ValuativeRel GroundTheory.LocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
theorem _root_.solution (m : ℤ) {a : ℕ} (t : unitsModFiltration k a) : ord ((shellPt m t : kˣ) : k) = m := by
  rw [shellPt, ord_units_mul, ord_unifUnit_zpow, mem_unitFiltrationUnits_zero_iff_ord.1 (unitsModRep_mem t), add_zero]
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
