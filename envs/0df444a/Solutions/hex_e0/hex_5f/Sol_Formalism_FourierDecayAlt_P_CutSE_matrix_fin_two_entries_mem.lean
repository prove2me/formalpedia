-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.matrix_fin_two_entries_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:58:02.434493+00:00
-- url     : https://prove2.me/submissions/f4b15da9-423f-4b88-aea3-e290d2dcf653

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A)
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {M : Matrix (Fin 2) (Fin 2) A} (h00 : M 0 0 ∈ S) (h01 : M 0 1 ∈ S) (h10 : M 1 0 ∈ S)
    (h11 : M 1 1 ∈ S) : ∀ i j, M i j ∈ S := by
  intro i j; fin_cases i <;> fin_cases j <;> assumption
end Formalism.FourierDecayAlt.P.CutSE
