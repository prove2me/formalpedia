-- Prove2me | Theorems.hex_14.hex_2e.Thm_QuantumLTF_Membership_Supplement_theorem_5_4_coherent
-- name    : QuantumLTF.Membership.Supplement.theorem_5_4_coherent
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-28T05:30:20.396768+00:00
-- url     : https://prove2.me/theorems/142e046f-4e79-44c1-96d6-cfa0d845d3b4
-- title:
--   Theorem 5.4, coherent form: band state to K direction copies with one unitary circuit
-- statement:
--   Let $K\ge1$, $D\ge 2K+1$ and $M=2^q\ge D$. There is a single $w$-independent unitary circuit $V$ over the elementary gate set, with no intermediate measurements, acting on the $n$ degree registers together with $e$ clean ancillas, and an embedding of $K$ output registers of $s$ qubits ($n\le 2^s$, with $\mathbb C^n$ embedded via binary labels), such that for every unit vector $w\in\mathbb R^n$ the reduced state of $V\big(|F_w^{B_K}\rangle\otimes|0^e\rangle\big)$ on the output registers is exactly
--   $$\big(|w\rangle\langle w|\big)^{\otimes K}.$$
--   Here $|F_w^{B_K}\rangle$ is the normalized projection of the Hermite state onto the degree band $B_K=\{K,\dots,2K\}$ (`bandKet`). The circuit uses
--   $$O\big(n(\log M+\log(nD))\big)+\tilde O\big(n+K\log(n+1)\big)$$
--   gates, with the same explicit bound as Theorem 5.4.
--
--   This is the coherent (deferred-measurement) form of Theorem 5.4. In the paper's proof (pp. 67–69) the outcome-dependent correction after measuring the blank markers is a permutation of registers, which can be carried out coherently by a sorting network within the same gate budget. It is a proof-engineering helper for Theorem 5.8, whose formal model is a single unitary circuit followed by one final measurement. There the measured channel of Theorem 5.4, with an arbitrary outcome-dependent circuit $W_t$, cannot be made coherent within the gate budget from its statement alone.
--
--   **Formalization Note** Stated with `measChannelOut` for $r=0$ measured wires (empty `meas`, `W = 1`), which is exactly the partial trace of $V\psi$ onto `out`. Constants $C,K'$ are fixed before $n,K,D,q$.
-- source:
--   Krivcenko, Nguyen, de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, arXiv:2609.40331, Theorem 5.4, Eq. (183), p. 67 (PDF p. 68); proof, pp. 67–69 (PDF pp. 68–70) — coherent form used for Theorem 5.8, p. 72

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow

namespace QuantumLTF.Membership.Supplement

open QAlgorithms QuantumLTF.Membership

/-- **Theorem 5.4, coherent form (deferred measurement).**  Same as `theorem_5_4`, but the whole
conversion is ONE `gates12` circuit `V` (no mid-circuit measurement, no classically controlled `W t`):
the reduced state of `V (|F_w^{B_K}⟩ ⊗ |0^e⟩)` on the `K` output registers `out` is exactly
`(|w⟩⟨w|)^{⊗K}`.  It is written with `measChannelOut` for `r = 0` measured wires
(empty `meas`, `W = 1`), which is the partial trace of `V ψ` onto `out`.
Gate bound: the same as in `theorem_5_4` for `|V| + |W t|`. -/
theorem theorem_5_4_coherent :
    ∃ C : ℝ, 0 < C ∧ ∃ K' : ℕ,
      ∀ (n K D q : ℕ), 1 ≤ K → 2 * K + 1 ≤ D → D ≤ 2 ^ q →
        ∃ (s e : ℕ) (V : Circuit gates12 (n * q + e)) (out : Fin (K * s) ↪ Fin (n * q + e)),
          n ≤ 2 ^ s ∧
          (V.size : ℝ) ≤
            C * n * (Real.log (2 ^ q) + Real.log (n * D)) +
              C * (n + K * Real.log (n + 1)) * Real.log ((K + 1) * (n + 1)) ^ K' ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            measChannelOut V.unitary (fun _ : Qubits 0 => 1)
              (⟨fun i => i.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin (n * q + e)) out
              (padKet e (bandKet n q K w)) = dirTensorPow s K w := by sorry

end QuantumLTF.Membership.Supplement
