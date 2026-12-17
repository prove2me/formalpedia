-- Prove2me | Theorems.hex_25.hex_31.Thm_GlobalTheory_Svd_LinkStd_stdTie_of_eq
-- name    : GlobalTheory.Svd.LinkStd.stdTie_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:21:52.835571+00:00
-- url     : https://prove2.me/theorems/2531b247-1d92-542d-b88b-d3be91a5a6e5
-- title:
--   Link Std: std Tie of eq
-- statement:
--   The Link Std construction uses the std Tie of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinkRStdTie.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinkRStdTie.lean#L10-L14

import Mathlib
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinkRStdTie
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Svd GlobalTheory.Svd.LinkStd
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd

theorem GlobalTheory.Svd.LinkStd.stdTie_of_eq {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Prm hL} {K : Ctx} (q : WPt p.s K) (R' : Formalism.L2.RecT q.O.ex)
    (h : RecPinE q R') {D : D7} {O : Obj D} {c : ℝ} (R : BdRec D O c)
    (e : (⟨D, O, R⟩ : Σ (D : D7) (O : Obj D), BdRec D O c) = ⟨q.w.D q.Z, q.O, R'⟩) : StdTie D O R.T.ker := by sorry
