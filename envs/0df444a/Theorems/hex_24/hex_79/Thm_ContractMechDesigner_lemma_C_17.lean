-- Prove2me | Theorems.hex_24.hex_79.Thm_ContractMechDesigner_lemma_C_17
-- name    : ContractMechDesigner.lemma_C_17
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:06.971103+00:00
-- url     : https://prove2.me/theorems/24794f51-3e0e-508a-a5ac-475776546c27
-- title:
--   Lemma C.17 — $U(\alpha,s)/U(\alpha,\ell)\ge s/\ell$
-- statement:
--   For $s\le\ell$, a contribution law $F$ satisfying Assumption 2.3 (in particular regular), a reward $r$ and a linear contract $\alpha\in[0,1]$: $s\cdot U(\alpha,\ell)\le\ell\cdot U(\alpha,s)$, where $U(\alpha,n)$ is the principal's utility under $\alpha$ with $n$ agents sharing $r$ and $F$.
--
--   Differences from the source:
--   - encoding: $U(\alpha,s)/U(\alpha,\ell)\ge s/\ell$ → $s\,U(\alpha,\ell)\le\ell\,U(\alpha,s)$; reason: no division by a possibly zero utility
--   - encoding: $U(\alpha,n)$ → the utility of any instance with $n$ agents sharing $r$ and $F$; reason: for a linear contract it depends only on $r$, $F$ and $n$
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.17, p. 50 (PDF 51)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Lemma C.17, p. 50 (PDF 51): for `s, ℓ ∈ ℕ` with `s ≤ ℓ`, any regular contribution law `F`
and any linear contract `α ∈ [0, 1]`, `U(α, s)/U(α, ℓ) ≥ s/ℓ`, where `U(α, n)` is the principal's
utility under `α` with `n` agents.

**Formalization Note.** Stated as `s · U(α, ℓ) ≤ ℓ · U(α, s)` (no division by a possibly zero
utility). `U(α, n)` is the utility of any instance with `n` agents sharing the reward `r` and the
law `F` (it depends on nothing else); `F` satisfies Assumption 2.3, which includes regularity. -/
theorem lemma_C_17 (r : ℝ) (μ : Measure ℝ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) {s ℓ m m' : ℕ}
    (hsℓ : s ≤ ℓ) (I : Instance s m) (J : Instance ℓ m') (hμ : Assumption23 μ)
    (hIr : ∀ i, reward I i = r) (hIF : ∀ i, contribLaw I i = μ)
    (hJr : ∀ i, reward J i = r) (hJF : ∀ i, contribLaw J i = μ) :
    (s : ℝ) * principalUtility J (linearContract m' α) ≤
      (ℓ : ℝ) * principalUtility I (linearContract m α) := by sorry

end ContractMechDesigner
