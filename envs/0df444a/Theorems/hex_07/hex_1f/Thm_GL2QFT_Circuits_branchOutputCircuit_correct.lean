-- Prove2me | Theorems.hex_07.hex_1f.Thm_GL2QFT_Circuits_branchOutputCircuit_correct
-- name    : GL2QFT.Circuits.branchOutputCircuit_correct
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T11:28:59.924761+00:00
-- url     : https://prove2.me/theorems/071f4488-3c26-5e37-b049-144bbb1c2d66
-- title:
--   Exact clean circuit for branch character arguments
-- statement:
--   Let $D$ describe $\mathbb F_q$ in a polynomial basis, with $q>2$, extension degree $r$, and label width $L=\lceil\log_2(q^2)\rceil$. The explicit branch-output circuit computes the coefficient program on every input label, branch bit and pair of base-field elements. It retains the input, writes both character-argument words with their labels, and clears all temporary wires. Its action on each encoded basis vector is exact. If $E$ is the binary length of $q-2$, its number of Clifford+T gates satisfies
--   $$|C_D|\le 2\,928\,000\,(E+1)r^2L^2.$$
--   This establishes correctness and polynomial size independently of the classical circuit-printer algorithm. The iteration fuel may be any integer large enough for the fixed-width arithmetic loops.
-- source:
--   Quantum Fourier transform toolbox mission; explicit circuit for GL2QFT.Circuits.branchOutputBaseProgram_uniform.

import Definitions.hex_f3.hex_4d.Def_GL2QFT_Circuits_BranchOutputCircuit
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL BranchOutputComputeRL BranchOutputCircuitRL

theorem GL2QFT.Circuits.branchOutputCircuit_correct (D : FieldData) (hq : 2 < D.q) (N : ℕ) (hN : Ready D N) :
    (circuit D N).length ≤ 2928000 * (((D.q-2).bits.length+1)*D.r*D.r*D.labW*D.labW) ∧
    ∀ x : Input D,
      act (circUnitary (circuit D N)) (ket (padTo (width D) (inputCode D x)))=
        ket (padTo (width D) (outputCode D x)) := by sorry
