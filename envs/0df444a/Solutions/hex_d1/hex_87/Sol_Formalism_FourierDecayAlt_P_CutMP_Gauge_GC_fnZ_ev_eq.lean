-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.fnZ_ev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:05:17.469157+00:00
-- url     : https://prove2.me/submissions/74e5a410-89df-4cc7-a29d-d628e8189ddc

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_e0.hex_53.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fnZ_val
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution {v : ℂ → ℂ} (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v (Ann P)) (q : Qp P.r P.TT) :
    MA.ext ((fnZ P v : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) =ᶠ[nhds q.1] (fun x : E P.r => v x.2) := by
  have h1 : IsOpen {x : MA.E P.r | ∀ l, x.1 l ≠ 0} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite
      (fun l => isOpen_ne_fun ((continuous_apply l).comp continuous_fst) continuous_const)
  have hopen : IsOpen (MA.Qset P.r P.TT) :=
    h1.inter (isOpen_lt continuous_const (Complex.continuous_normSq.comp continuous_snd))
  filter_upwards [hopen.mem_nhds q.2] with x hx
  simp only [MA.ext, dif_pos hx]
  exact fnZ_val P hv ⟨x, hx⟩
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
