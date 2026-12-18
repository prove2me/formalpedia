-- Prove2me | Theorems.hex_24.hex_77.Thm_EqualPay_lemma_D_2
-- name    : EqualPay.lemma_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:23.479545+00:00
-- url     : https://prove2.me/theorems/2477d5c8-45aa-538b-983c-6b433ad06a6d
-- title:
--   Lemma D.2 (corrected: Algorithm 6 candidates are contracts; V ⊆ U in line 9) — a dropout-stable small-payment set S⋆ ⊆ A' is matched up to 1/256 by a candidate of Algorithm 6
-- statement:
--   For every binary-action instance with XOS $f$, every objective $\varphi$ BEST on it, every $t\in[0,1]$ and $S^\star\subseteq A'$ with $t\le1/|S^\star|$ and $S^\star$ dropout stable with respect to $\alpha^{eq}(t,S^\star)$, and every run of Algorithm 6: some candidate $(\alpha,S)$ of the run is an equal-pay Appendix B contract with $S\in NE(\alpha)$ and $\varphi(\alpha,S)\ge f(S^\star)/256$.
--
--   Differences from the source:
--   - correction: line 9: V from Lemma 2.6's demand query with 0/0 = 0 for unpaid zero-cost agents → agents outside U priced out, so V ⊆ U; reason: the proof uses |V| ≤ ⌊k/8⌋ (Σα ≤ 1/2 for α^eq(4/k, V), p. 39); with 0/0 = 0 the demand bundle may add unpaid zero-cost agents, which α^eq(4/k, V) would pay, possibly with Σα > 1. Excluded: nothing (Lemma 2.6's guarantee holds for the restricted query)
--   - correction: line 2: the pair (α^eq(c_i/f({i}), {i}), {i}) for every i → only for i with c_i ≤ f({i}); reason: for f({i}) = 0 < c_i or c_i > f({i}) the payment is ∞ or > 1, not a contract; the proof uses these pairs only for i ∈ A'. Excluded: those non-contract pairs
--   - reading: log n in line 4 → ⌊log₂ n⌋; reason: y doubles with j and must reach f(S⋆) ≤ n max f({i})
--   - reading: α⋆ = α^eq(t, S⋆) an equal-pay contract → t ∈ [0, 1]; reason: a contract pays in [0, 1]
--   - reading: (α, S) ∈ C an equal-pay contract and equilibrium pair → α an equal-pay Appendix B contract and S ∈ NE(α), as conclusions; reason: the lemma's wording and Σα ≤ 1 (p. 33)
--   - encoding: prices c/0 = ∞ → price 2; reason: with 0 ≤ f ≤ 1 monotone no demand bundle contains an action of price 2
--   - generalization: φ a BEST objective (Definitions B.1, B.2: BEST on every instance, computed by a polynomial-time value-oracle algorithm) → φ any real function of (α, S) that is BEST on the given instance; reason: the statement concerns one instance; every BEST objective restricts to one that is BEST on it
--   - encoding: the output of Algorithm 6 → every run of the relation IsAlg6Run (all ties and arbitrary choices quantified); reason: the paper breaks ties arbitrarily; a statement about every run is a statement about every implementation
--   - encoding: a binary-action instance (|T_i| = 1) → an instance with m = n and owner = id; reason: every binary-action instance is a relabelling of one whose i-th action belongs to agent i
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma D.2, p. 39 (proof pp. 39–40)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST
import Definitions.hex_2d.hex_26.Def_EqualPay_Alg6

set_option autoImplicit false

namespace EqualPay

/-- **Lemma D.2** (arXiv:2601.15478v2, p. 39; proof pp. 39–40). Let `α⋆ = α^eq(t, S⋆)` be an equal-pay contract with
`t ≤ 1/|S⋆|`, `S⋆` dropout stable with respect to `α⋆` and `S⋆ ⊆ A' = {i ∈ [n] | c_i/f({i}) ≤ 1/2}`. When `f` is
XOS, there is an equal-pay contract and equilibrium pair `(α, S) ∈ C` (Algorithm 6) with
`φ(α, S) ≥ f(S⋆)/256`.

**Formalization Note** Binary actions (agents = actions = `[n]`, `owner = id`), `φ` any BEST objective on the
instance, `t ∈ [0, 1]`, and every run of Algorithm 6 (any demand answers and choices of `U`); `C` is the final
candidate set. -/
theorem lemma_D_2 {n : ℕ} (I : Instance n n) (hown : I.owner = id) (hI : I.IsValid) (hxos : IsXOS I.f)
    (φ : (Fin n → ℝ) → Finset (Fin n) → ℝ) (hφ : I.IsBESTOn φ) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (Ss : Finset (Fin n)) (hSA : Ss ⊆ alg6Aprime I) (ht : t ≤ 1 / (Ss.card : ℝ))
    (hds : I.IsDropoutStable (alphaEq t Ss) Ss) (tr : Alg6Trace n) (htr : IsAlg6Run I φ tr) :
    ∃ x ∈ tr.candidates I, IsEqualPay x.1 ∧ IsIRContract x.1 ∧ I.IsNE x.1 x.2 ∧ I.f Ss / 256 ≤ φ x.1 x.2 := by sorry

end EqualPay
