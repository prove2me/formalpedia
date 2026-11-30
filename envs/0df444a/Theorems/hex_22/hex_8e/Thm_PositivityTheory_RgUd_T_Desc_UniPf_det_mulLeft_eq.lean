-- Prove2me | Theorems.hex_22.hex_8e.Thm_PositivityTheory_RgUd_T_Desc_UniPf_det_mulLeft_eq
-- name    : PositivityTheory.RgUd.T.Desc.UniPf.det_mulLeft_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:00.523966+00:00
-- url     : https://prove2.me/theorems/228e430f-cb57-5778-a701-4f736f9d5944
-- title:
--   Uni Pf: det mul Left eq
-- statement:
--   The Uni Pf construction uses the det mul Left eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CommutingInverses/InvCommOfComm.lean#L98-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/CommutingInverses/InvCommOfComm.lean#L98-L125

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_e4.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CommutingInverses_InvCommOfComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.UniPf
open PositivityTheory.RgUd.T

theorem PositivityTheory.RgUd.T.Desc.UniPf.det_mulLeft_eq {n : ℕ} {k : Type} [Field k] [CharZero k] (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
    (hZ : CR Z) (a : Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) :
    LinearMap.det (LinearMap.mulLeft k a) = LinearMap.det (LinearMap.mulRight k a) := by sorry
