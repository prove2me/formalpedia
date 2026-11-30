-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.hasExponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:03:27.730356+00:00
-- url     : https://prove2.me/submissions/212f291f-e4af-4bff-9ea3-154643fa5ade

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
import Theorems.hex_0f.hex_d4.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_mem_unitFilt_iff
import Theorems.hex_ee.hex_42.Thm_GroundTheory_LocalField_unitFiltrationUnits_quasiCharConductor_le_ker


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
theorem _root_.solution (χ : kˣ →* ℂˣ) (hχ : Continuous χ) :
    GlobalTheory.LocLanglands.HasExponent χ (quasiCharConductor χ) := by
  refine ⟨fun x hx => unitFiltrationUnits_quasiCharConductor_le_ker hχ ((mem_unitFilt_iff _ x).1 hx), fun b hb => ?_⟩
  by_contra h
  push Not at h
  have hle : quasiCharConductor χ ≤ b :=
    Nat.sInf_le (fun x hx => MonoidHom.mem_ker.2 (h x ((mem_unitFilt_iff b x).2 hx)))
  omega
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
