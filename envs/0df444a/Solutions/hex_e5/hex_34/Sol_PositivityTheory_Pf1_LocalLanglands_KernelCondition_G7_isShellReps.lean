-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.isShellReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:03:28.359648+00:00
-- url     : https://prove2.me/submissions/fb845af3-e938-41e6-96cd-5748cd530421

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
import Theorems.hex_cb.hex_c3.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_ord_eq
import Theorems.hex_ed.hex_40.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_ord_shellPt
import Theorems.hex_38.hex_92.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_shell_val_le_iff
import Theorems.hex_9d.hex_99.Thm_GroundTheory_LocalField_eq_of_mem_unitsModCoset
import Theorems.hex_d3.hex_9e.Thm_GroundTheory_LocalField_mem_unitsModCoset_mk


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
open Classical
namespace PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
theorem _root_.solution {n : ℤ} {a : ℕ} (ha : 1 ≤ a) :
    GlobalTheory.LocLanglands.IsShellReps (unifUnit k ^ n) a
      (Finset.univ.image (shellPt (k := k) (n - a) (a := a))) := by
  classical
  have hc : GlobalTheory.SmGL.ord k (unifUnit k ^ n) = n := by rw [ord_eq, ord_unifUnit_zpow]
  refine ⟨fun r hr => ?_, fun y hy => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hr
    rw [ord_eq, ord_shellPt, hc]
  · rw [hc, ord_eq] at hy
    set u : kˣ := unifUnit k ^ (-(n - a)) * y
    have hu0 : u ∈ unitFiltrationUnits k 0 := by
      rw [mem_unitFiltrationUnits_zero_iff_ord, ord_units_mul, ord_unifUnit_zpow, hy]
      ring
    refine ⟨shellPt (n - a) (QuotientGroup.mk ⟨u, hu0⟩ : unitsModFiltration k a),
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (shell_val_le_iff ha y _).2 (mem_unitsModCoset_mk hu0)⟩, ?_⟩
    rintro r ⟨hr, hv⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hr
    rw [eq_of_mem_unitsModCoset ((shell_val_le_iff ha y t').1 hv) (mem_unitsModCoset_mk hu0)]
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
