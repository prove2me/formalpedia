-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.nabs_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:37:56.068355+00:00
-- url     : https://prove2.me/submissions/1521c9e0-806f-423f-92dd-8c239fec9e54

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
import Theorems.hex_cb.hex_c3.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_ord_eq
import Theorems.hex_bf.hex_52.Thm_GlobalTheory_LGrp_nabs_eq_zpow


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
theorem _root_.solution (n : ℤ) : GlobalTheory.SplitWeil.nabs k (unifUnit k ^ n) = (residueCard k : ℝ) ^ (-n) := by
  rw [GlobalTheory.LGrp.nabs_eq_zpow, ord_eq, ord_unifUnit_zpow]
  rfl
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
