-- Prove2me | Theorems.hex_02.hex_d7.Thm_QEC_Coding_BDL26TransposedStoppedDecoder_zCorrection_level_two
-- name    : QEC.Coding.BDL26TransposedStoppedDecoder.zCorrection_level_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T17:22:48.8255+00:00
-- url     : https://prove2.me/theorems/02d7d05c-bcbe-448f-807f-708497ba0a1f
-- title:
--   BDL26 Transposed Stopped Decoder: z Correction level two
-- statement:
--   Physical C2 really stops immediately and retains the entire base correction.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TransposedStoppedDecoder.lean#L149-L167
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TransposedStoppedDecoder.lean#L149-L167

import Definitions.hex_f9.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder_Base
import Definitions.hex_d7.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_History
import Definitions.hex_28.hex_2f.Def_QEC_Coding_CSS_DaviesLocality
import Definitions.hex_81.hex_c3.Def_QEC_Coding_CSS_Distance
import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TransposedStoppedDecoder
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RZMap1CoordinateBridge MultiscaleDecoder
open PauliSymplectic BDL26CSSHamiltonian
open scoped Classical BigOperators

theorem QEC.Coding.BDL26TransposedStoppedDecoder.zCorrection_level_two (S : OddScale) (v : ZSyndromeDomain S 0) :
    zCorrection S 0 v = dualBaseDecode S v.val := by sorry
