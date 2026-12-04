-- Prove2me | solution 1 for Bridge.TateSpanAlt.smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:02:41.601776+00:00
-- url     : https://prove2.me/submissions/73f0737d-8c4a-41cd-8e1a-9db5892cd170

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_8e.hex_77.Thm_Bridge_TateSpanAlt_mem_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt
namespace Bridge.TateSpanAlt
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K : FinExt l) (c : ℚ_[l]) (a : ℤ) (x : P.R.BdR) (hx : x ∈ (P.PD K).Fil a) :
    c • x ∈ (P.PD K).Fil a := by
  have h0 := (T.fil K 0 _).1 (mem_zero l P AI T K (isIntegral_algebraMap (x := c)))
  refine (T.fil K a _).2 ?_
  rw [Algebra.smul_def, map_mul]
  have := Reformulated.AutPerF.BdR.mul_mem_fil (p := l) (R := Per.OC l) h0 ((T.fil K a _).1 hx)
  rw [zero_add] at this
  exact this
end Bridge.TateSpanAlt
