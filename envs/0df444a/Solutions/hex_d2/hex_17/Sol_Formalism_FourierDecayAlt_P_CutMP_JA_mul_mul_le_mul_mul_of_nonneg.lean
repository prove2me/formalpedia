-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.mul_mul_le_mul_mul_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:59:49.136481+00:00
-- url     : https://prove2.me/submissions/93fd3f0a-250e-4430-8caf-ef1103271ce4

import Definitions.hex_59.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAlg
import Definitions.hex_a5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocCC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution {a b x y : ℝ} (h : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) : a * x * y ≤ b * x * y :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy
end Formalism.FourierDecayAlt.P.CutMP.JA
