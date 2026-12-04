-- Prove2me | Theorems.hex_1e.hex_15.Thm_GlobalTheory_ObjExCompare_hyp_iff
-- name    : GlobalTheory.ObjExCompare.hyp_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:24:58.890457+00:00
-- url     : https://prove2.me/theorems/1e1534ad-9002-529e-b0b8-c11de6e1a007
-- title:
--   Obj Ex Compare: hyp iff
-- statement:
--   The Obj Ex Compare construction uses the hyp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean#L237-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean#L237-L244

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}

theorem GlobalTheory.ObjExCompare.hyp_iff (eps c6 Cb : ℝ) (he : 0 < eps) : ∃ x0 : ℝ, ∀ (C : FC) (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ),
    s.eps = eps → x0 ≤ s.x →
    ((H.CT2 = C.CT2 ∧ HostGood s C.P.Cpde 4 c6 Cb H q0 ∧ LeastPrimeCong H q0) ↔
      (ArithData C s H q0 Arith.bsH ∧ H.secondSet_card_lower_bound ∧ ThinOK s c6 H ∧ BadOK s Cb H)) := by sorry
