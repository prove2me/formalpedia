-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.bigRep_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:51.397238+00:00
-- url     : https://prove2.me/submissions/39ef46be-bb8f-4a31-9375-6e57969983fe

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
import Theorems.hex_be.hex_2e.Thm_PositivityTheory_Rg_Cz_J_bigM_reg
import Theorems.hex_e7.hex_b4.Thm_PositivityTheory_Rg_Cz_J_bigM_one
import Theorems.hex_90.hex_43.Thm_PositivityTheory_Rg_Cz_J_bigM_mul
import Theorems.hex_d7.hex_14.Thm_PositivityTheory_Rg_Cz_J_bigM_star
import Theorems.hex_c3.hex_d4.Thm_PositivityTheory_Rg_Cz_J_bigM_der
import Theorems.hex_f9.hex_a0.Thm_PositivityTheory_Rg_Cz_J_bigD_star
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution : BigRep := by
  intro E _ _ _ a Q _ _ lab s
  exact
    { one := bigM_one lab s
      mul := bigM_mul lab s
      reg := bigM_reg lab s
      star := bigM_star lab s
      der := fun c X h0 hc I J => bigM_der lab s c X h0 hc I J
      dstar := bigD_star lab s }
end PositivityTheory.Rg.Cz.J
