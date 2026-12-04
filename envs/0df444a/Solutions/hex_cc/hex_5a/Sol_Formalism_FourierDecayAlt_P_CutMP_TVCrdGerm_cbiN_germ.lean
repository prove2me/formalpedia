-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TVCrdGerm.cbiN_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:49:43.311984+00:00
-- url     : https://prove2.me/submissions/c14c7303-7298-4a8c-90b7-a4294577309a

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_c7.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdGerm
import Theorems.hex_3c.hex_77.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdGerm_cbiOp_germ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVCrdGerm
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutMP
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.TVCrdGerm
theorem _root_.solution (i : ℕ) {f₁ f₂ : (Fin r → ℂ) → X} {c : Fin r → ℂ} (h : f₁ =ᶠ[𝓝 c] f₂) :
    cbiN r i f₁ =ᶠ[𝓝 c] cbiN r i f₂ := by
  unfold cbiN
  split_ifs with hi
  · exact cbiOp_germ _ h
  · exact EventuallyEq.rfl
end Formalism.FourierDecayAlt.P.CutMP.TVCrdGerm
