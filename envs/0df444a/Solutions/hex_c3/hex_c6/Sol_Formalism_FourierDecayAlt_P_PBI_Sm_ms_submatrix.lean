-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.ms_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:37.411163+00:00
-- url     : https://prove2.me/submissions/e6029cdf-733c-42f9-8434-453f31fa8ebb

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution {m' n' : Type*} [Fintype m'] [Fintype n'] {f : E → Matrix m n ℂ} (hf : MS f x)
    (e1 : m' → m) (e2 : n' → n) : MS (fun y => (f y).submatrix e1 e2) x := fun i j => hf (e1 i) (e2 j)
end Formalism.FourierDecayAlt.P.PBI.Sm
