-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.entries_mem_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:13:27.431867+00:00
-- url     : https://prove2.me/submissions/e7cfef37-bc10-4670-b5d1-0ad62ea51dbc

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P5.HerA
theorem _root_.solution {M N : M2 (SlopeTestRemainingChoices S A)} (hM : E2 𝒜 M) (hN : E2 𝒜 N) : E2 𝒜 (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact (entSub 𝒜).sum_mem fun k _ => (entSub 𝒜).mul_mem (hM i k) (hN k j)
end Formalism.FourierDecayAlt.P5.HerA
