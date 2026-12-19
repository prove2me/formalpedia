-- Prove2me | solution 1 for UpperTheory.V.Af.MinimalHyps.toClassicalTheorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:41:37.236784+00:00
-- url     : https://prove2.me/submissions/bbb91286-64ba-4663-8fd2-9b3e73ac50ae

import Definitions.hex_0c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatLoc
import Definitions.hex_b7.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_LocCompC
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_DefQuatExists
import Definitions.hex_bd.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_NewformRepOf
import Definitions.hex_f8.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MinimalHyps
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_fa.hex_50.Thm_UpperTheory_V_Af_newformRepOf
import Theorems.hex_fc.hex_7a.Thm_UpperTheory_V_Br_quadBC0_of_quadBaseChange
import Theorems.hex_bd.hex_eb.Thm_UpperTheory_V_Z_Bc_galoisRepRankTwoReal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Af
open UpperTheory.V.Published
namespace UpperTheory.V.Af
namespace MinimalHyps
theorem _root_.solution (h : MinimalHyps) : Hypotheses₂ :=
  { litN := h.litN, cohC := h.cohC, conjC := h.conjC, borelC := h.borelC,
    galR := Z.Bc.galoisRepRankTwoReal_of h.galR, smoR := h.smoR, gkR := h.gkR, admR := h.admR, bc := Br.quadBC0_of_quadBaseChange h.bc,
    newform := newformRepOf h.ssR h.admR }
end MinimalHyps
end UpperTheory.V.Af
