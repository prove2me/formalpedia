-- Prove2me | Theorems.hex_05.hex_ca.Thm_QLSSimOpt_lemma_5_5
-- name    : QLSSimOpt.lemma_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:20.88408+00:00
-- url     : https://prove2.me/theorems/05ca1aab-08fb-57fd-bd02-234f7e7f5529
-- title:
--   Lemma 5.5 — QSVT correction: an exact block of c_{κ,η}(A) with ‖c_{κ,η}(A) − (I + κ⁻²A⁻²)/4‖ ≤ η/2, O(κ log(1/η)) queries
-- statement:
--   There is an absolute $C>0$ such that for every $d\ge1$, $a$, $\kappa\ge2$ and $0<\eta<1/2$ there are a real polynomial $p=p_{1/\kappa,\eta}$ with the properties of Lemma 2.5 and $\deg p\le C\kappa\log(1/\eta)$, and, for $c_{\kappa,\eta}=(1+2p)/4$, an oracle circuit CorrectSolution$(U_A;\kappa,\eta)$ on $C\otimes D$ with at most $a+C$ signal qubits in $C$, at most $C\kappa\log(1/\eta)$ matrix queries, at most $C\kappa(a+1)\log(1/\eta)$ extra gates and no vector query, such that for every Hermitian invertible $A$ with $\|A\|\le1$, $\|A^{-1}\|\le\kappa$ and every exact $(1,a,0)$-block-encoding $U_A$: the $C=0$ block equals $c_{\kappa,\eta}(A)$ on the embedded $\mathbb C^d$ (38), and $\|c_{\kappa,\eta}(A)-(I+\kappa^{-2}A^{-2})/4\|\le\eta/2$ (39).
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - encoding: log (natural, §2.1) → `Real.log`; log(1/ε) > log 2 > 0 on 0 < ε < 1/2, log d = 0 at d = 1, log κ ≥ log 2; reason: same values on the stated domains
--   - reading: "let c_{κ,η} be the polynomial from Lemma 5.4" → there exist a polynomial p with Lemma 2.5's properties and degree ≤ Cκ log(1/η), and c_{κ,η} = (1 + 2p)/4; reason: Lemma 2.5 is quoted, not an item; its existence claim enters here (brief, Lemma 5.4 reading)
--   - reading: (38) as an operator identity → the C-zero block acts on every embedded vector of C^d as c_{κ,η}(A); circuit fixed from d, a, κ, η; reason: data-register convention; for d = 2ⁿ this is (38)
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 5.5, p. 22

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_3d.hex_08.Def_QLSSimOpt_Refine

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 5.5 (QSVT correction), arXiv:2609.33686v1, p. 22. There is an absolute `C` such that for
all `d ≥ 1`, `a`, `κ ≥ 2` and `0 < η < 1/2` there are a polynomial `p = p_{1/κ,η}` with the properties
of Lemma 2.5 and degree at most `Cκ log(1/η)`, and, for `c_{κ,η} = (1 + 2p)/4`, a circuit
`CorrectSolution(U_A; κ, η)` on `C ⊗ D` with at most `a + C` signal qubits in `C`, at most
`Cκ log(1/η)` matrix queries, at most `Cκ(a+1) log(1/η)` extra gates and no vector query, such that
for every normalized Hermitian input `A` with exact `(1, a, 0)`-block-encoding `U_A`:
`(⟨0|_C ⊗ I)CorrectSolution(|0⟩_C ⊗ I) = c_{κ,η}(A)` (38) (on the embedded `ℂ^d`) and
`‖c_{κ,η}(A) − (I + κ⁻²A⁻²)/4‖ ≤ η/2` (39). -/
theorem lemma_5_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ (d a : ℕ) (κ η : ℝ), 1 ≤ d → 2 ≤ κ → 0 < η → η < 1 / 2 →
      ∃ p : Polynomial ℝ, IsNegPowApprox κ⁻¹ η p ∧
        (p.natDegree : ℝ) ≤ C * κ * Real.log (1 / η) ∧
        ∃ (cq : ℕ) (c : QLSCircuit a (Nat.clog 2 d) (cq + Nat.clog 2 d)),
          (cq : ℝ) ≤ a + C ∧ (c.queries .mat : ℝ) ≤ C * κ * Real.log (1 / η) ∧
          (c.gates : ℝ) ≤ C * κ * (a + 1) * Real.log (1 / η) ∧ c.queries .vec = 0 ∧
          ∀ (A : Matrix (Fin d) (Fin d) ℂ)
            (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
            (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
            A.IsHermitian → IsUnit A → specNorm A ≤ 1 → specNorm A⁻¹ ≤ κ →
            IsBlockEncOn (dataEmb d) 1 0 UA A →
              ActsOnEmbeddedAs (dataEmb d) (zeroBlock (c.mat (qlsOrc UA Ub)))
                (matPoly (corrPoly p) A) ∧
              specNorm (matPoly (corrPoly p) A -
                (1 / 4 : ℂ) • (1 + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (A⁻¹ * A⁻¹))) ≤ η / 2 := by sorry

end QLSSimOpt
