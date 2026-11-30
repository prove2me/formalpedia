-- Prove2me | solution 1 for APSCounting893.Main.sparse_to_circuit_native_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:45:40.815833+00:00
-- url     : https://prove2.me/submissions/0cf74af1-4959-4443-a314-0be344424ddd

import Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
import Theorems.hex_98.hex_79.Thm_APSCounting893_Main_uniform_sparse_circuit_encoding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma sparse_native_reduction :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (S : SparseSystem n),
        validSparse P S →
        ∃ C : ArithmeticCircuit n, ValidCircuit P C ∧
          (∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) ∧
          f ([true] ++ P.encode ++ encodeSparse S)=[false] ++ P.encode ++ C.encode ∧
          (PolynomialAPS P (circuitPolynomials P C) ↔ PolynomialAPS P (sparsePolynomials P S)) := by
  obtain ⟨f,hf,hCode⟩ := uniform_sparse_circuit_encoding
  refine ⟨f,hf,?_⟩
  intro P n S hS
  obtain ⟨hValid,hNoDiv,hAPS,hCount,hPolys⟩ := sparse_circuit_correctness P S hS
  exact ⟨sparseToArithmeticCircuit S,hValid,hNoDiv,hCode P n S,hAPS⟩
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (S : SparseSystem n),
        validSparse P S →
        ∃ C : ArithmeticCircuit n, ValidCircuit P C ∧
          (∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) ∧
          f ([true] ++ P.encode ++ encodeSparse S)=[false] ++ P.encode ++ C.encode ∧
          (PolynomialAPS P (circuitPolynomials P C) ↔ PolynomialAPS P (sparsePolynomials P S)) := by
  exact sparse_native_reduction
