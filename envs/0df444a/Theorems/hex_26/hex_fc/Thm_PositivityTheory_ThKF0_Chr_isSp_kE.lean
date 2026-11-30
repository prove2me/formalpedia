-- Prove2me | Theorems.hex_26.hex_fc.Thm_PositivityTheory_ThKF0_Chr_isSp_kE
-- name    : PositivityTheory.ThKF0.Chr.isSp_kE
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:53:30.284693+00:00
-- url     : https://prove2.me/theorems/26fc329d-51a7-42bd-9e1d-339a18fd87e2
-- title:
--   Chr: is Sp k E
-- statement:
--   The Chr construction uses the is Sp k E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/BoxCancel.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/BoxCancel.lean#L77-L80

import Definitions.hex_0e.hex_41.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_SchrodingerApplyZeroOfFst
import Definitions.hex_e2.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_BoxCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix GlobalTheory.WeilM
variable {R : Type} [CommRing R] {κ κ₁ : Type}
variable [Fintype κ] [Fintype κ₁]

theorem PositivityTheory.ThKF0.Chr.isSp_kE (p : κ → Prop) [DecidablePred p] : IsSp (kE R p) := by sorry
