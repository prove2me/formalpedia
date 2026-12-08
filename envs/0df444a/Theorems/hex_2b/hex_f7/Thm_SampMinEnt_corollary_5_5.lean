-- Prove2me | Theorems.hex_2b.hex_f7.Thm_SampMinEnt_corollary_5_5
-- name    : SampMinEnt.corollary_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:58.179063+00:00
-- url     : https://prove2.me/theorems/2bf7351d-c8e0-57ac-bbbb-dd70d388324b
-- title:
--   Corollary 5.5, p. 23 — splitting chain rule $H(A|BC)_{\rho^\alpha}+H(B|C)_{\rho^\alpha/\sigma}\ge H(AB|C)_{\rho/\sigma}-\Delta/m$
-- statement:
--   Let $|\Psi_{ABCD}\rangle\ne0$, $\sigma_C\ge0$ with $\operatorname{supp}\rho_C\subseteq\operatorname{supp}\sigma_C$ and $m\ge1$. For the split states of Lemma 5.4 with the equally spaced thresholds $h_\alpha=h_0+\alpha\Delta/m$,
--   $$H(A|BC)_{\rho^\alpha}+H(B|C)_{\rho^\alpha/\sigma}\ge H(AB|C)_{\rho/\sigma}-\frac\Delta m,\qquad\Delta=H(AB|C)_{\rho/\sigma}-H(A|BC)_\rho-H(B|C)_{\rho/\sigma},$$
--   for every $\alpha\in[m]$. Taking $B$ a one-point system gives the version "with $B$ removed".
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - generalization: ρ_ABCD = |Ψ⟩⟨Ψ| a pure state → any nonzero vector; reason: Definition 6.1 applies the corollary to subnormalised split states; Ψ ≠ 0 keeps ∆ finite (EReal ⊤ − ⊤ = ⊥ must not decide the statement, trap 1)
--   - encoding: any m ∈ ℕ → 1 ≤ m; reason: ∆/m is undefined at m = 0
--   - encoding: also valid with B removed → the instance b = a one-point type; reason: H_B ≅ ℂ is a trivial system (p. 23)
--   - encoding: supp ρ ⊆ supp σ assumed throughout (footnote 14) → an explicit hypothesis SuppLE; reason: the standing assumption of footnote 14 written as a binder
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Corollary 5.5, p. 23 (PDF 23)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Corollary 5.5 and its proof, p. 23: "Let ρ_ABCD = |Ψ_ABCD⟩⟨Ψ_ABCD|
be a pure state and let σ_C be a nonnegative operator. Then for any m ∈ ℕ
H(A|BC)_{ρ^α} + H(B|C)_{ρ^α/σ} ≥ H(AB|C)_{ρ/σ} − ∆/m where ∆ := H(AB|C)_{ρ/σ} − H(A|BC)_ρ −
H(B|C)_{ρ/σ}, and where ρ^α_ABCD = |Ψ^α_ABCD⟩⟨Ψ^α_ABCD| is defined by (33) or (34) … as in
Lemma 5.4. … Proof. Here we choose h_α = h_0 + α∆/m … We point out that the statement of
Corollary 5.5 is also valid with B removed from all expressions."
"With B removed" is the instance `b := Unit` (a trivial system, H_B ≅ ℂ) of the statement.
-/

namespace SampMinEnt

/-- Corollary 5.5 for the equally spaced split (`splitVec55`), any nonzero vector `|Ψ_ABCD⟩`,
`m ≥ 1`; with `b` a one-point type it is the version "with B removed". -/
theorem corollary_5_5 {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] (Ψ : (a × (b × c)) × d → ℂ) (hΨ : Ψ ≠ 0)
    (σ : Matrix c c ℂ) (hσ : σ.PosSemidef) (hsupp : SuppLE (ptraceLeft (ptraceLeft (stateABC Ψ))) σ)
    (m : ℕ) (hm : 1 ≤ m) (i : Fin m) :
    entAB_C Ψ σ - (entAB_C Ψ σ - entA_BC Ψ - entB_C Ψ σ) * (((m : ℝ)⁻¹ : ℝ) : EReal) ≤
      entA_BC (splitVec55 Ψ σ m i) + entB_C (splitVec55 Ψ σ m i) σ := by sorry

end SampMinEnt
