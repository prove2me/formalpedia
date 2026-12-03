-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.ms_Pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:10:46.826153+00:00
-- url     : https://prove2.me/submissions/3a0c17d9-2e23-4834-9190-70affb40ca6a

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_93.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_const
import Theorems.hex_3d.hex_c5.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_sub
import Theorems.hex_f8.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_Qm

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
variable {r : ℕ} (T T' : ℝ)
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution : MS (fun Z : G.Mat (r + 1) => Pm (Matrix.of Z)) Z0 := by
  unfold Pm
  exact ms_sub (ms_const 1) (ms_Qm T T' Z0 hT hT' hU)
end Formalism.FourierDecayAlt.P.PBI.Sm
