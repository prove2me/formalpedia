-- Prove2me | solution 1 for GlobalTheory.T.oneParamUnitaryMatrix_eq_exp_lieAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:06:52.538134+00:00
-- url     : https://prove2.me/submissions/4f753b96-27b4-493e-a511-864f22ae2453

import Mathlib
import Definitions.hex_24.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamUnitaryMatrixEqExpLieAlgebra
import Mathlib
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_eb.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamUnitaryMatrixEqExpLieAlgebraStatement
import Theorems.hex_87.hex_fe.Thm_GlobalTheory_OneParamUnitary_oneParam_eq_exp_lieU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (u : ℝ → Matrix (Fin n) (Fin n) ℂ), Continuous u → u 0 = 1 → (∀ s t, u (s + t) = u s * u t) → (∀ t, u t ∈ Formalism.QuantumDeterminants.UH G) → ∃ Y ∈ GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.lieU G, ∀ t : ℝ, u t = NormedSpace.exp (t • Y) := by
  first | exact @GlobalTheory.OneParamUnitary.oneParam_eq_exp_lieU | exact GlobalTheory.OneParamUnitary.oneParam_eq_exp_lieU | (intros; apply GlobalTheory.OneParamUnitary.oneParam_eq_exp_lieU <;> assumption)
end _root_.GlobalTheory.T
