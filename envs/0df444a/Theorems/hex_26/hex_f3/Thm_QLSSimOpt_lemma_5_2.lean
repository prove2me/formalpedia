-- Prove2me | Theorems.hex_26.hex_f3.Thm_QLSSimOpt_lemma_5_2
-- name    : QLSSimOpt.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:05.353104+00:00
-- url     : https://prove2.me/theorems/26f3b31f-787e-55cb-849b-d58ac0fc9f3c
-- title:
--   Lemma 5.2 — QSVT kernel filter: an exact block of R_{δ,η}(H/α_H), ‖R_{δ,η}(H/α_H) − P‖ ≤ η, O(κ log(1/η)) queries, no vector queries
-- statement:
--   Set $\alpha_H=1+\kappa^{-1}$, $\delta=\min\{1/(\kappa\alpha_H),1/\sqrt{12}\}$ and let $R_{\delta,\eta}$ be the polynomial (33). There is an absolute $C>0$ such that for every $d\ge1$, $a$, $\kappa\ge2$ and $0<\eta<1/2$ there is an oracle circuit FilterKernel$(U_A;\kappa,\eta)$ on $F\otimes G\otimes D$ with at most $a+C$ signal qubits in $F$, at most $C\kappa\log(1/\eta)$ matrix queries, at most $C\kappa(a+1)\log(1/\eta)$ extra gates and no vector query, such that for every Hermitian invertible $A$ with $\|A\|\le1$, $\|A^{-1}\|\le\kappa$ and every exact $(1,a,0)$-block-encoding $U_A$: $(\langle0|_F\otimes I)\,\mathrm{FilterKernel}\,(|0\rangle_F\otimes I)=R_{\delta,\eta}(H/\alpha_H)$ on the embedded $G\otimes\mathbb C^d$ (34), and $\|R_{\delta,\eta}(H/\alpha_H)-P\|\le\eta$ (35).
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - encoding: log (natural, §2.1) → `Real.log`; log(1/ε) > log 2 > 0 on 0 < ε < 1/2, log d = 0 at d = 1, log κ ≥ log 2; reason: same values on the stated domains
--   - reading: (34) as an operator identity → the F-zero block acts on every embedded vector of G ⊗ C^d as R_{δ,η}(H/α_H) (`ActsOnEmbeddedAs`); circuit fixed from d, a, κ, η; reason: data-register convention; for d = 2ⁿ this is (34)
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 5.2, p. 22

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_3d.hex_08.Def_QLSSimOpt_Refine

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 5.2 (QSVT kernel filter), arXiv:2609.33686v1, p. 22. With `α_H = 1 + κ⁻¹`,
`δ = min{1/(κα_H), 1/√12}` and `R_{δ,η}` of (33): there is an absolute `C` such that for all `d ≥ 1`,
`a`, `κ ≥ 2` and `0 < η < 1/2` there is a circuit `FilterKernel(U_A; κ, η)` on `F ⊗ G ⊗ D` with at most
`a + C` signal qubits in `F`, at most `Cκ log(1/η)` matrix queries, at most `Cκ(a+1) log(1/η)` extra
gates and no vector query, such that for every normalized Hermitian input `A` with exact
`(1, a, 0)`-block-encoding `U_A`: `(⟨0|_F ⊗ I)FilterKernel(|0⟩_F ⊗ I) = R_{δ,η}(H/α_H)` (34) (on the
embedded `G ⊗ ℂ^d`) and `‖R_{δ,η}(H/α_H) − P‖ ≤ η` (35). -/
theorem lemma_5_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (d a : ℕ) (κ η : ℝ), 1 ≤ d → 2 ≤ κ → 0 < η → η < 1 / 2 →
      ∃ (f : ℕ) (c : QLSCircuit a (Nat.clog 2 d) (f + (2 + Nat.clog 2 d))),
        (f : ℝ) ≤ a + C ∧ (c.queries .mat : ℝ) ≤ C * κ * Real.log (1 / η) ∧
        (c.gates : ℝ) ≤ C * κ * (a + 1) * Real.log (1 / η) ∧ c.queries .vec = 0 ∧
        ∀ (A : Matrix (Fin d) (Fin d) ℂ)
          (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
          (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
          A.IsHermitian → IsUnit A → specNorm A ≤ 1 → specNorm A⁻¹ ≤ κ →
          IsBlockEncOn (dataEmb d) 1 0 UA A →
            ActsOnEmbeddedAs (gdEmb d) (zeroBlock (c.mat (qlsOrc UA Ub)))
              (matPoly (filterPoly (filterDelta κ) η) ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A)) ∧
            specNorm (matPoly (filterPoly (filterDelta κ) η)
              ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A) - kerP κ A) ≤ η := by sorry

end QLSSimOpt
