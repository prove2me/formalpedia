-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.hasConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:58:10.237128+00:00
-- url     : https://prove2.me/submissions/9b119e60-0d9c-46cb-b236-2eb3879f7fbe

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
import Theorems.hex_0f.hex_b5.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_val_le_iff_mem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_73.hex_1d.Thm_GroundTheory_LocalField_normalizedValuation_eq_exp_ord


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
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (h1 : ψ ≠ 1) :
    GlobalTheory.SplitWeil.HasConductor ψ (unifUnit k ^ addCharConductor ψ) := by
  intro x
  rw [val_le_iff_mem x (unifUnit k ^ addCharConductor ψ), ord_unifUnit_zpow]
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    · have htriv : IsTrivialOn ψ (ord x) := fun y hy => h y (by
        rw [← normalizedValuation_le_iff, normalizedValuation_eq_exp_ord hx]; exact hy)
      exact (mem_valBall_iff_le_ord hx).2 ((isTrivialOn_iff hψ h1 (ord x)).1 htriv)
  · intro hx y hy
    exact isTrivialOn_addCharConductor hψ h1 y ((normalizedValuation_le_iff.2 hy).trans hx)
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
