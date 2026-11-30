-- Prove2me | solution 1 for GlobalTheory.T.curveModel_exists_all_primes_allPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:59.104128+00:00
-- url     : https://prove2.me/submissions/0206afd5-9e2a-47f7-a7ae-18fb1538eaee

import Mathlib
import Definitions.hex_27.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPoints
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPointsStatement
import Theorems.hex_4e.hex_de.Thm_GlobalTheory_CurveRecord_curveInst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG), GenValInjSt h j hG → CompSplitSt h j hG → (∀ (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF), BigAt h j hj hG G → BIRSt h j hj hG G) → CurveInstSt h j hj := by
  first | exact @GlobalTheory.CurveRecord.curveInst | exact GlobalTheory.CurveRecord.curveInst | (intros; apply GlobalTheory.CurveRecord.curveInst <;> assumption)
end _root_.GlobalTheory.T
