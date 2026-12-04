-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.CAS.smooth0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:53:31.406263+00:00
-- url     : https://prove2.me/submissions/1f882521-3487-450a-878e-df0c1c0fa2ba

import Definitions.hex_0d.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjSCut
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_eb.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliUnderIntegral
import Definitions.hex_28.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.ER.CAS
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.ER.CAS
theorem _root_.solution {a : B.Mat k r → ℂ} (ha : ContDiff ℝ ∞ a) : Q.SmoothLev k r 0 Set.univ a := by
  exact fun g₀ _ => ⟨Set.univ, a, isOpen_univ, trivial, ha.contDiffOn, fun _ _ _ => rfl⟩
end Formalism.FourierDecayAlt.P.CutMP.ER.CAS
