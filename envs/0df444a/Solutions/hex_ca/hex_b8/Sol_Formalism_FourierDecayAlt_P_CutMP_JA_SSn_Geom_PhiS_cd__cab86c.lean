-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.PhiS_cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:10.446431+00:00
-- url     : https://prove2.me/submissions/49853fa1-fa47-4894-aeff-509eba203791

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_8c.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomInvSqrt
import Theorems.hex_66.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_phiS_cd
import Theorems.hex_36.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_PhiS_eq
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open scoped ContDiff Topology
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (PhiS c) := by
  rw [PhiS_eq]
  exact Complex.ofRealCLM.contDiff.comp ((phiS_cd hc).comp Complex.reCLM.contDiff)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
