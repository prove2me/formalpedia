-- Prove2me | Theorems.hex_46.hex_d7.Thm_P2M_Formalism_L2_SG_Pf_ChiNHomPf_nxt_cong__43b3b2cc94dc
-- name    : P2M_Formalism_L2_SG_Pf_ChiNHomPf_nxt_cong__43b3b2cc94dc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:45:58.140351+00:00
-- url     : https://prove2.me/theorems/46d714d6-a03f-5de8-a228-2666f176d9e0
-- title:
--   P2 M Formalism L2 SG Pf Chi NHom Pf nxt cong  43b3b2cc94dc: P2 M Formalism L2 SG Pf Chi NHom Pf nxt cong  43b3b2cc94dc
-- statement:
--   The P2 M Formalism L2 SG Pf Chi NHom Pf nxt cong  43b3b2cc94dc construction uses the P2 M Formalism L2 SG Pf Chi NHom Pf nxt cong  43b3b2cc94dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNHomPf.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNHomPf.lean#L38-L46

import Mathlib
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_76.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNHomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ChiNHomPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_Formalism_L2_SG_Pf_ChiNHomPf_nxt_cong__43b3b2cc94dc {y : X.B.I.Gf} (hcy : Formalism.L2.SG.NormCut.NCong X y) (a : Fin D.R.rS) :
    (X.B.I.fmat y - 1) *ᵥ nxt X.e0 X.z0 a ∈ Mo X.B.I X.B.g (X.e0 '' {b | b.1 < a.1 + 1}) := by sorry

alias «Formalism».«L2».«SG».«Pf».«ChiNHomPf».«nxt_cong'» := P2M_Formalism_L2_SG_Pf_ChiNHomPf_nxt_cong__43b3b2cc94dc
