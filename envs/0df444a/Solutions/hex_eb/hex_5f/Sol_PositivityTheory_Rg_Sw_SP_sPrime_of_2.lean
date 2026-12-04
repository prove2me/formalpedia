-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.SP.sPrime_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:31:59.062782+00:00
-- url     : https://prove2.me/submissions/3392c94a-359c-45a1-aa88-e33a7789a621

import Definitions.hex_ab.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SPrimeOf
import Definitions.hex_01.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBound
import Definitions.hex_09.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_GBClose
import Definitions.hex_33.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_IntegrableOfBound
import Definitions.hex_47.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Integr
import Definitions.hex_42.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsGainA
import Definitions.hex_5e.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SPrimeOfAlt
import Theorems.hex_f2.hex_e5.Thm_P2M_PositivityTheory_Rg_Sw_SP_sPrime_of__182e85c27232
import Theorems.hex_e8.hex_71.Thm_PositivityTheory_Rg_Sw_WR_B_clsBound
import Theorems.hex_d3.hex_68.Thm_PositivityTheory_Rg_Sw_WR_I_integr
import Theorems.hex_c8.hex_d4.Thm_PositivityTheory_Rg_Sw_WR_Ib_ibp
import Theorems.hex_34.hex_be.Thm_PositivityTheory_Rg_Sw_WR_K_GB_clsGainB
import Theorems.hex_98.hex_c3.Thm_PositivityTheory_Rg_Sw_WR_Z_chain
import Theorems.hex_70.hex_f6.Thm_PositivityTheory_Rg_Sw_WR_Z_ext
import Theorems.hex_88.hex_b4.Thm_PositivityTheory_Rg_Sw_WR_ibp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution : SPrimeOf :=
  sPrime_of' PositivityTheory.Rg.Sw.WR.B.clsBound PositivityTheory.Rg.Sw.WR.K.GB.clsGainB PositivityTheory.Rg.Sw.WR.ibp PositivityTheory.Rg.Sw.WR.I.integr
    PositivityTheory.Rg.Sw.WR.Z.chain PositivityTheory.Rg.Sw.WR.Z.ext
end PositivityTheory.Rg.Sw.SP
