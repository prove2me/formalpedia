-- Prove2me | Theorems.hex_0f.hex_4a.Thm_QIPCPQMA_lemma_6_2
-- name    : QIPCPQMA.lemma_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:19.968539+00:00
-- url     : https://prove2.me/theorems/0f4a8f7f-47b1-5830-bd06-94e5ae3b65bd
-- title:
--   Lemma 6.2 — acceptance of the repeated random stabilizer test
-- statement:
--   Let $C=\mathrm{CSS}(H_X,H_Z)$ be a stabilizer code on $M$ qubits, where $H_X\in\mathbb F_2^{c_X\times M}$ and $H_Z\in\mathbb F_2^{c_Z\times M}$ are parity-check matrices of classical locally testable codes with soundness $\rho$. Let $|\psi\rangle=\sum_{(a,b)\in\mathcal S}\alpha_{a,b}X(a)Z(b)|\eta_{a,b}\rangle$ be a state, the $|\eta_{a,b}\rangle$ unit codewords. Then the $c$-round test of Definition 6.1 satisfies
--
--   $$\Pr[\text{accept}]\ \le\ \sum_{(a,b)\in\mathcal S}|\alpha_{a,b}|^2\Big(1-\frac{\rho}{2M}\,\mathrm{wt}_{cent}(X(a)Z(b))\Big)^{c}.$$
--
--   The test thus certifies that the witness is close to a codeword, error by error.
--
--   Differences from the source:
--   - reading: {|η_{a,b}⟩} a family of codewords → unit vectors |η_{a,b}⟩ ∈ C for (a,b) ∈ 𝒮; reason: as in Lemma 2.12, from which the decomposition comes; with non-unit codewords |α_{a,b}|² is not the weight of the component and the bound fails
--   - encoding: sample a row r_W of H_W → hypotheses c_X ≥ 1 and c_Z ≥ 1; reason: a row can be sampled only from a nonempty matrix; nondegeneracy
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 24, PDF 27, Lemma 6.2

import Definitions.hex_1b.hex_24.Def_QIPCPQMA_StabTest

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 6.2 (p. 24, PDF 27). Let `C = CSS(H_X, H_Z)` be a stabilizer code
on `M` qubits with `H_X ∈ 𝔽₂^{c_X×M}`, `H_Z ∈ 𝔽₂^{c_Z×M}` parity-check matrices of classical
locally testable codes with soundness `ρ`. If `ψ = ∑_{(a,b)∈𝒮} α_{a,b} X(a)Z(b)|η_{a,b}⟩` is a
state with unit codewords `|η_{a,b}⟩`, the `c`-round test of Definition 6.1 accepts `ψ` with
probability at most `∑_{(a,b)∈𝒮} |α_{a,b}|² (1 − (ρ/(2M)) wt_cent(X(a)Z(b)))^c`. -/
theorem lemma_6_2 {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (hcss : IsCSS HX HZ) (hcX : 0 < cX) (hcZ : 0 < cZ)
    (ρ : ℝ) (hX : IsLTC HX ρ) (hZ : IsLTC HZ ρ)
    (α : F2Vec M × F2Vec M → ℂ) (η : F2Vec M × F2Vec M → QVec M)
    (hη : ∀ ab ∈ repSet HX HZ, InCode HX HZ (η ab) ∧ nsq (η ab) = 1)
    (ψ : QVec M) (hψdef : ψ = ∑ ab ∈ repSet HX HZ, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab))
    (hψ : nsq ψ = 1) (c : ℕ) :
    stabTestAccept HX HZ c ψ ≤
      ∑ ab ∈ repSet HX HZ, ‖α ab‖ ^ 2 *
        (1 - ρ / (2 * M) * (wtCent HX HZ ab.1 ab.2 : ℝ)) ^ c := by sorry

end QIPCPQMA
