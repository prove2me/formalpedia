-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_co
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:15:03.621624+00:00
-- url     : https://prove2.me/submissions/c3624c6f-ff3e-49b0-af3f-048997e1d1c0

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution {c : E → Co r} (h1 : ∀ a, ContDiffAt ℝ ∞' (fun y => (c y).1 a) x)
    (h2 : ∀ a, ContDiffAt ℝ ∞' (fun y => (c y).2.1 a) x) (h3 : ContDiffAt ℝ ∞' (fun y => (c y).2.2.1) x)
    (h4 : ContDiffAt ℝ ∞' (fun y => (c y).2.2.2) x) : ContDiffAt ℝ ∞' c x := (contDiffAt_pi.mpr h1).prodMk ((contDiffAt_pi.mpr h2).prodMk (h3.prodMk h4))
end Formalism.FourierDecayAlt.P.PBI.Sm
