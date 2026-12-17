-- Prove2me | Theorems.hex_0f.hex_6f.Thm_RealQT_lemma_B_7
-- name    : RealQT.lemma_B_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:44.985005+00:00
-- url     : https://prove2.me/theorems/0f6f1ceb-2591-536e-8c99-29ebe9a804b6
-- title:
--   Lemma B.7 — $(\bar I^{(n)},\bar J^{(n)})$ absorb smaller-fold pairs (corrected: $k\ge1$)
-- statement:
--   For $1\le k\le n$, write $X\otimes I^{\otimes(n-k)}$ for a $k$-fold matrix padded with the identity on the remaining $n-k$ factors. Then
--
--   $$
--   \begin{aligned}
--   (\bar I^{(k)}\otimes I^{\otimes(n-k)})\bar I^{(n)}&=\bar I^{(n)}(\bar I^{(k)}\otimes I^{\otimes(n-k)})=(\bar I^{(n)})^2,\\
--   (\bar J^{(k)}\otimes I^{\otimes(n-k)})\bar J^{(n)}&=\bar J^{(n)}(\bar J^{(k)}\otimes I^{\otimes(n-k)})=(\bar J^{(n)})^2,\\
--   (\bar I^{(k)}\otimes I^{\otimes(n-k)})\bar J^{(n)}&=\bar J^{(n)}(\bar I^{(k)}\otimes I^{\otimes(n-k)})=\bar J^{(n)},\\
--   (\bar J^{(k)}\otimes I^{\otimes(n-k)})\bar I^{(n)}&=\bar I^{(n)}(\bar J^{(k)}\otimes I^{\otimes(n-k)})=\bar J^{(n)}.
--   \end{aligned}
--   $$
--
--   So $(\bar I^{(n)},\bar J^{(n)})$ is a global representation of $(1,i)$ that absorbs the representations of smaller groups of subsystems.
--
--   Differences from the source:
--   - correction: $\forall k\le n$ → $1\le k\le n$ (written $n=k+m$, $k\ge1$, $m\ge0$); reason: $\bar I^{(0)},\bar J^{(0)}$ are undefined, so $k=0$ has no meaning
--   - encoding: $\bar I^{(k)}\otimes_K I^{\otimes(n-k)}$ → Kronecker product with the identity on the last $m$ factors, reindexed by $\{0,1\}^k\times\{0,1\}^m\cong\{0,1\}^{k+m}$; reason: the source pads on the last factors
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 46 (PDF p. 46), Lemma B.7, eqs. (70a)–(70d)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Lemma B.7** (eqs. (70a)–(70d), p. 46). For `1 ≤ k ≤ n` (here `n = k + m`), with
`X ↦ X ⊗ I^{⊗m}` padding a `k`-fold matrix by the identity on the last `m` folds:
`(Ī⁽ᵏ⁾⊗I^{⊗m}) Ī⁽ⁿ⁾ = Ī⁽ⁿ⁾ (Ī⁽ᵏ⁾⊗I^{⊗m}) = (Ī⁽ⁿ⁾)²`, `(J̄⁽ᵏ⁾⊗I^{⊗m}) J̄⁽ⁿ⁾ = J̄⁽ⁿ⁾ (J̄⁽ᵏ⁾⊗I^{⊗m}) = (J̄⁽ⁿ⁾)²`,
`(Ī⁽ᵏ⁾⊗I^{⊗m}) J̄⁽ⁿ⁾ = J̄⁽ⁿ⁾ (Ī⁽ᵏ⁾⊗I^{⊗m}) = J̄⁽ⁿ⁾`, `(J̄⁽ᵏ⁾⊗I^{⊗m}) Ī⁽ⁿ⁾ = Ī⁽ⁿ⁾ (J̄⁽ᵏ⁾⊗I^{⊗m}) = J̄⁽ⁿ⁾`. -/
theorem lemma_B_7 (k m : ℕ) (hk : 1 ≤ k) :
    let pad : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ →
        Matrix (Fin (k + m) → Fin 2) (Fin (k + m) → Fin 2) ℝ :=
      fun X => Matrix.reindex (phaseAppend k m) (phaseAppend k m)
        (X ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ))
    (pad (Ibar k) * Ibar (k + m) = Ibar (k + m) * Ibar (k + m) ∧
      Ibar (k + m) * pad (Ibar k) = Ibar (k + m) * Ibar (k + m)) ∧
    (pad (Jbar k) * Jbar (k + m) = Jbar (k + m) * Jbar (k + m) ∧
      Jbar (k + m) * pad (Jbar k) = Jbar (k + m) * Jbar (k + m)) ∧
    (pad (Ibar k) * Jbar (k + m) = Jbar (k + m) ∧ Jbar (k + m) * pad (Ibar k) = Jbar (k + m)) ∧
    (pad (Jbar k) * Ibar (k + m) = Jbar (k + m) ∧ Ibar (k + m) * pad (Jbar k) = Jbar (k + m)) := by sorry

end RealQT
