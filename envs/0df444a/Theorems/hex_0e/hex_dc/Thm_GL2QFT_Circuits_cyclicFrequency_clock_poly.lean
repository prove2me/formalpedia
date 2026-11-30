-- Prove2me | Theorems.hex_0e.hex_dc.Thm_GL2QFT_Circuits_cyclicFrequency_clock_poly
-- name    : GL2QFT.Circuits.cyclicFrequency_clock_poly
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T06:12:32.280572+00:00
-- url     : https://prove2.me/theorems/0edca3a3-f3a3-50da-ab7a-538980095f40
-- title:
--   Coherent finite-clock readout, modular subtraction and uncomputation
-- statement:
--   Uniformly compile a finite-clock frequency-subtraction circuit for a polynomial-width modulus. On $|a,F_x\rangle$, its clean output overlap with $|F_x,a-x\rangle$ must be at least the exact nearest-residue success probability of the specified dyadic clock minus $1/M$. The overlap is phase sensitive. A circuit may use the inverse dyadic Fourier transform and modular translations to estimate the frequency, subtract the rounded estimate, reverse estimation and swap.
-- source:
--   R. Cleve and J. Watrous, Fast parallel circuits for the quantum Fourier transform, arXiv:quant-ph/0006004, Section 7.1; A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026. Positive Fourier convention as in Quantum Fourier transform toolbox, arXiv:2608.28573.

import Definitions.hex_6f.hex_27.Def_GL2QFT_Circuits_CyclicFrequency
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity

theorem GL2QFT.Circuits.cyclicFrequency_clock_poly (A : CyclicInterval.Data) :
    ∃ (m : FieldData → ℕ → ℕ) (c : ∀ D k,List (Instr (m D k))) (f : Str → Str) (C : ℕ),
      PolyTimeComputable f ∧ ∀ D,A.P D → ∀ k,
        f (D.encData++encNat k)=encNat (m D k)++encLayer (c D k) ∧
        (c D k).length≤ C*(Nat.log 2 D.q+k+2)^C ∧ 2*A.W D≤ m D k ∧
        ∀ a x : ZMod (A.N D),
          success (A.N D) (clock (A.W D) k) x - 1/(clock (A.W D) k:ℝ) ≤
          overlap (A.W D) (m D k) (A.N D) (c D k) a x := by sorry
