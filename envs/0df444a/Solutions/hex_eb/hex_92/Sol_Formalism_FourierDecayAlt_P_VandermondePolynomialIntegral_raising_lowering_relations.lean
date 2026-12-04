-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.raising_lowering_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:09:32.40861+00:00
-- url     : https://prove2.me/submissions/7598da74-bc4a-4208-9297-ca430b6fbc59

import Definitions.hex_fe.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolyTopOf
import Definitions.hex_6f.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingLoweringRelations
import Theorems.hex_3d.hex_60.Thm_Formalism_FourierDecayAlt_P_PBE_isCompact_gN_le
import Theorems.hex_ec.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBG_kr_AA_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
theorem _root_.solution : KrAA := by
  intro k r Wp Wq _ _ _ _ _ _ Bs F hF u x hx
  obtain ⟨hs, ⟨R, hR⟩, -⟩ := hF
  exact (PBG.kr_AA_cpt Bs hs (Formalism.FourierDecayAlt.P.PBE.isCompact_gN_le k r R)
    (fun g hg hgC => by
      by_contra hne
      exact hgC (hR g hg hne)) r le_rfl u 0 hx).1
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
