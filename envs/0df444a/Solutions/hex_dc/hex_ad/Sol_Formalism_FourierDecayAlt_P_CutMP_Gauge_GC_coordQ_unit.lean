-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.coordQ_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:22:25.424465+00:00
-- url     : https://prove2.me/submissions/2b753726-8c90-4f8d-9f89-f919a27b901b

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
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
theorem _root_.solution (hTT : 0 ≤ P.TT) (v : M.Var P.r) : IsUnit (coordQ v : SmQ P.r P.TT) := by
  have hne : ∀ x ∈ MA.Qset P.r P.TT, MA.coordE v x ≠ 0 := by
    intro x hx
    have hz : MA.zE v x ≠ 0 := by
      unfold MA.zE
      split_ifs with h
      · exact hx.1 _
      · intro h0
        have h1 : P.TT < Complex.normSq x.2 := hx.2
        rw [h0, Complex.normSq_zero] at h1
        linarith
    unfold MA.coordE
    split_ifs
    · exact hz
    · exact (map_ne_zero _).mpr hz
  have hmem : (fun q : MA.Qp P.r P.TT => (MA.coordE v q.1)⁻¹) ∈ MA.smSub P.r P.TT := by
    show ContDiffOn ℝ MA.sm (MA.ext (fun q : MA.Qp P.r P.TT => (MA.coordE v q.1)⁻¹)) (MA.Qset P.r P.TT)
    have h1 : ContDiffOn ℝ MA.sm (fun x => (MA.coordE v x)⁻¹) (MA.Qset P.r P.TT) :=
      (MA.coordE_smooth v).contDiffOn.inv hne
    exact h1.congr (fun x hx => by simp [MA.ext, hx])
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  funext q
  show MA.coordE v q.1 * (MA.coordE v q.1)⁻¹ = 1
  exact mul_inv_cancel₀ (hne q.1 q.2)
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
