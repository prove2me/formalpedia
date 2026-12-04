-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.cq_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:31.833059+00:00
-- url     : https://prove2.me/submissions/6541d5e2-1e59-4efe-8c5b-f3b8c990789b

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_20.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPConseq
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
variable {k r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution {U₀ : Set ((Fin r → ℂ) × Q.Mx k r)} {Φ : Q.Fn k r X}
    (h : Q.SmoothFam k r (Fin.last r) U₀ Φ) {c : Fin r → ℂ} {g : Q.Mx k r} (hx : (c, g) ∈ U₀)
    (hg : g ∈ Q.Glev k r (Fin.last r)) : ContDiffAt ℝ ∞ (fun c' => Φ c' g) c := by
  obtain ⟨U, F, hU, hxU, hF, hEq⟩ := h (c, g) hx hg
  have hcont : Continuous (fun c' : Fin r → ℂ => (c', g)) := continuous_id.prodMk continuous_const
  have hev : (fun c' => Φ c' g) =ᶠ[nhds c] (fun c' => F (c', g)) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with c' hc'
    exact hEq (c', g) hc' hg
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (hF.contDiffAt (hU.mem_nhds hxU)).comp c (contDiff_id.prodMk contDiff_const).contDiffAt
end Formalism.FourierDecayAlt.P.CutMP
