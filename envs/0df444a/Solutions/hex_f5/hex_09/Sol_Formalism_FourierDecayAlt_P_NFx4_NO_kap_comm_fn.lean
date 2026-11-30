-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.kap_comm_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:03:00.43168+00:00
-- url     : https://prove2.me/submissions/234b732f-979b-4ea6-8233-b0c9519a2b73

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) (f : M.Ty P → ℂ) {g : A} (hg : g ∈ d.L.fns ∪ {d.L.nab, d.L.nabs}) :
    Commute (d.κ f) g := hRel.2.1 f g hg
end Formalism.FourierDecayAlt.P.NFx4.NO
