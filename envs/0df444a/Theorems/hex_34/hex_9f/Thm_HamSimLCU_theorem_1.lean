-- Prove2me | Theorems.hex_34.hex_9f.Thm_HamSimLCU_theorem_1
-- name    : HamSimLCU.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:42.386869+00:00
-- url     : https://prove2.me/theorems/349fde9d-2702-54a3-aec6-82ea59e827ff
-- title:
--   Theorem 1 — $e^{-iHt}$ simulated by products of linear combinations of unitaries with error and failure probability $\le\epsilon$ in $\tilde O(m^2hte^{1.6\sqrt{\log(mht/\epsilon)}})$ operations
-- statement:
--   There are constants $C>0$, $c\in\mathbb N$ and $T_0$ with the following property. Let $m\in\mathbb N$ and $h,t,\epsilon>0$ with $m\ge T_0$, $ht\ge T_0$ and $1/\epsilon\ge T_0$, and put $g=m^2ht\,e^{1.6\sqrt{\log(mht/\epsilon)}}$. Then there is a procedure $P$ that:
--
--   * is built from measured linear combinations of products of exponentials $e^{-iH_j\tau}$;
--   * is fixed from $(m,h,t,\epsilon)$ alone;
--   * uses at most $Cg(\log g)^c$ elementary operations and exponentials (i.e. $\tilde O(g)$).
--
--   For every $n$, every $H=\sum_{j=1}^mH_j$ with Hermitian $H_j\in\mathbb C^{2^n\times2^n}$ and $\|H_j\|\le h$, and every unit input $\psi$: with probability at least $1-\epsilon$, $P$ succeeds and its output state is within $\epsilon$ of $e^{-iHt}\psi$.
--
--   Differences from the source:
--   - reading: 'e^{−iHt} can be simulated on a quantum computer … as a product of linear combinations of unitary operators' → a procedure of the class Proc m (adaptive steps of single-qubit ancilla gates and controlled exponentials e^{−iH_jτ}, ancillas measured), fixed before H is given; reason: the paper's algorithm is such a procedure; fixing it before H excludes the trivial 'apply e^{−iHt}'
--   - reading: 'with failure probability and error at most ϵ' → for every unit input ψ, Pr[the run succeeds and its normalized output is within ϵ of e^{−iHt}ψ] ≥ 1 − ϵ; reason: failure probability ≤ ϵ and error ≤ ϵ on success; a factor 2 between the operator and the state error is absorbed by Õ
--   - reading: 'elementary operations and exponentials of the H_js' → cost P = maximum over runs of gates (ancilla gates and controlled exponentials) plus ancilla measurements; reason: the cost model of the paper (exponentials plus ancilla operations)
--   - reading: 'in the limit of large m, ht, 1/ϵ … uses Õ(m²hte^{1.6√log(mht/ϵ)})' → ∃ C > 0, c, T₀ chosen before the instance with cost ≤ C g (log g)^c whenever m, ht, 1/ϵ ≥ T₀; reason: Õ(g) = O(g polylog g) with a threshold on all three parameters; natural logarithm
--   - encoding: h a given constant, t, ϵ → 0 < h, 0 < t, 0 < ϵ; reason: log(mht/ϵ) and the limit need positive parameters
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Theorem 1, p. 1

import Mathlib
import Definitions.hex_e6.hex_3c.Def_HamSimLCU_LCUProcedure
import Definitions.hex_85.hex_45.Def_HamSimLCU_MultiProduct

/-!
# Theorem 1 (arXiv:1202.5822v1, p. 1)

There are constants `C > 0`, `c` and `T₀` such that for all `m`, `h, t, ϵ > 0` with
`m, ht, 1/ϵ ≥ T₀` there is a procedure `P` built from measured linear combinations of products of
exponentials `e^{−iH_jτ}` (`Proc m`), fixed from `(m, h, t, ϵ)` alone, using at most
`C g (log g)^c` gates and measurements, `g = m² h t e^{1.6 √(log(mht/ϵ))}` (i.e.
`Õ(m² h t e^{1.6√log(mht/ϵ)})`), such that for every `n`, every `H = ∑_{j=1}^m H_j` with Hermitian
`H_j ∈ ℂ^{2^n×2^n}`, `‖H_j‖ ≤ h`, and every unit input `ψ`, with probability at least `1 − ϵ` the run
succeeds and its output state is within `ϵ` of `e^{−iHt}ψ`.
-/

namespace HamSimLCU

open Matrix

theorem theorem_1 :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∃ T₀ : ℝ, ∀ (m : ℕ) (h t ϵ : ℝ), 0 < h → 0 < t → 0 < ϵ →
      T₀ ≤ m → T₀ ≤ h * t → T₀ ≤ 1 / ϵ →
      ∃ P : Proc m,
        (cost P : ℝ) ≤
          C * ((m : ℝ) ^ 2 * h * t * Real.exp (1.6 * Real.sqrt (Real.log (m * h * t / ϵ)))) *
            Real.log ((m : ℝ) ^ 2 * h * t *
              Real.exp (1.6 * Real.sqrt (Real.log (m * h * t / ϵ)))) ^ c ∧
        ∀ (n : ℕ) (H : Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), IsHamFamily H h →
          ∀ ψ : Fin (2 ^ n) → ℂ, SparseHamSim.IsUnitVec ψ →
            1 - ϵ ≤ goodProb H (fun φ => vnorm (φ - evolU H t *ᵥ ψ) ≤ ϵ) P ψ := by sorry

end HamSimLCU
