-- Prove2me | solution 1 for UpperTheory.V.TR.contDiffAt_extZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:30:44.984132+00:00
-- url     : https://prove2.me/submissions/9d9f0398-7631-4a6b-9cad-99e758371d02

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_c3.hex_24.Thm_UpperTheory_V_TR_unit_ne_zero
import Theorems.hex_c2.hex_a9.Thm_UpperTheory_V_TR_exists_lin
import Theorems.hex_87.hex_6d.Thm_UpperTheory_V_TR_extZero_eventually
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_56.hex_ed.Thm_GlobalTheory_CuspRep_exists_lin
import Theorems.hex_d3.hex_01.Thm_GlobalTheory_CuspRep_extZero_eventually
import Theorems.hex_57.hex_1c.Thm_GlobalTheory_CuspRep_unit_ne_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]
namespace UpperTheory.V.TR
theorem _root_.solution (ψ : (ι → ℝ)ˣ →* ℂˣ) (hψ : Continuous ψ) (u : (ι → ℝ)ˣ) :
    ContDiffAt ℝ ∞ (extZero ψ) u := by
  obtain ⟨L, hL⟩ := exists_lin ψ hψ
  refine ContDiffAt.congr_of_eventuallyEq ?_ (extZero_eventually hL u)
  refine contDiffAt_const.mul (ContDiffAt.cexp (L.contDiff.contDiffAt.comp _ (contDiffAt_pi.2 fun i => ?_)))
  exact ((contDiffAt_apply ℝ ℝ i _).div_const _).log (by rw [div_self (unit_ne_zero u i)]; exact one_ne_zero)
end UpperTheory.V.TR
