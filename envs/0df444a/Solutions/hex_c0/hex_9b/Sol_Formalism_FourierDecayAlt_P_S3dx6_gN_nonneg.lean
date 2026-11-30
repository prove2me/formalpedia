-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.S3dx6.gN_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:39.144662+00:00
-- url     : https://prove2.me/submissions/f4f32ca2-57a5-4e2c-abfc-134804e46c46

import Definitions.hex_14.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasSgsPow
import Definitions.hex_15.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiMajNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.S3dx6
theorem _root_.solution (g : Mx k r) : 0 ≤ B.gN g := Real.sqrt_nonneg _
end Formalism.FourierDecayAlt.P.S3dx6
