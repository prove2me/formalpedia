-- Prove2me | Theorems.hex_47.hex_7c.Thm_SqueezeSense_lemma_28
-- name    : SqueezeSense.lemma_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:56.84549+00:00
-- url     : https://prove2.me/theorems/477c7de5-8824-59d1-a3d8-d94ae1ed8473
-- title:
--   Lemma 28 — full-time trees: distinguishability adds up over blocks
-- statement:
--   Consider the simplified access model with $T\in\mathbb N_+$, $z\ge1$ and block laws $\{q_s\}$. Assume a constant $C$ satisfies, for every $T$-time tree $\mathcal T$,
--   $$\mathbb E_{s\neq0}\ \tfrac12\big\|P^{(\mathcal T)}_s-P^{(\mathcal T)}_0\big\|_1\le C\qquad\text{(H66)}.$$
--   Then every full-time tree $\mathcal A$ of total time depth $n$ satisfies
--   $$\mathbb E_{s\neq0}\ \tfrac12\big\|P^{(\mathcal A)}_s-P^{(\mathcal A)}_0\big\|_1\le nC\qquad\text{(H67)}.$$
--
--   Differences from the source:
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - reading: T-time and full-time trees whose nodes prescribe experiments only → trees that may contain coin nodes, both in the hypothesis and in the conclusion; reason: Lemma 24's simulation needs internal randomness, and the bound fed into this lemma (Lemma 37/47) holds for trees with coin nodes; the coin-free trees are the paper's
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 28, p. 66

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 28: in the simplified access model (`T ≥ 1`, `z ≥ 1`, block laws `q_s`), if
`E_{s≠0} ½‖P_s^{(𝒯)} - P_0^{(𝒯)}‖₁ ≤ C` for every `T`-time tree `𝒯` (H66), then every full-time
tree `𝒜` of total time depth `n` satisfies `E_{s≠0} ½‖P_s^{(𝒜)} - P_0^{(𝒜)}‖₁ ≤ n C` (H67). -/
theorem lemma_28 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (C : ℝ)
    (hC : ∀ B : TTree, B.IsTTimeTree T →
      avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) *
        tInt (fun l => ediff (B.leafLaw (vz z) (q s) l) (B.leafLaw (vz z) (q (zeroStr T)) l))) ≤ ENNReal.ofReal C)
    {α : Type} (n : ℕ) (F : FTree T α) (hF : F.Valid ((n * T : ℕ) : ℝ) n 0) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) *
        fInt (fun l => ediff (F.leafLaw (vz z) (q s) l) (F.leafLaw (vz z) (q (zeroStr T)) l))) ≤
      ENNReal.ofReal (n * C) := by sorry

end SqueezeSense
