-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviConj.stab_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:28:55.790313+00:00
-- url     : https://prove2.me/submissions/7b3457bf-bf77-437f-8f7e-c26331643aee

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_06.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduci
import Definitions.hex_7f.hex_2c.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_RestrictRoots
import Definitions.hex_c4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviConj
open Polynomial
variable {E : Type} [Field E] (s : E →+* E) {n r : ℕ}
namespace GlobalTheory.CompanionTheory.LeviConj
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) E} {X : Matrix (Fin n) (Fin r) E} {j : Fin r}
    (hA : Stab A X j) (hB : Stab B X j) : Stab (A * B) X j := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hB
  exact ⟨C * D, by rw [Matrix.mul_assoc, hD, ← Matrix.mul_assoc, hC, Matrix.mul_assoc]⟩
end GlobalTheory.CompanionTheory.LeviConj
