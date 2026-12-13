-- Prove2me | Theorems.hex_3f.hex_73.Thm_SqueezeSense_lemma_37
-- name    : SqueezeSense.lemma_37
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:47.315139+00:00
-- url     : https://prove2.me/theorems/3f736663-d9cc-5d2f-9a13-920ca797812a
-- title:
--   Lemma 37 — every $T$-time tree is exponentially uninformative about the parity
-- statement:
--   For every $T$-time tree $\mathcal T$ of the CV Learning Parity analysis,
--   $$\mathbb E_{s\neq0}\ \tfrac12\big\|P^{(\mathcal T)}_s-P^{(\mathcal T)}_0\big\|_1\le\exp\Big(-\frac{e^{-3z^2}\,T}{90}\Big).$$
--
--   Differences from the source:
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 37, p. 81

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 37: for every `T`-time tree `𝒯` of the CV Learning Parity analysis,
`E_{s≠0} ½‖P_s^{(𝒯)} - P_0^{(𝒯)}‖₁ ≤ exp(-e^{-3z²} T / 90)`. -/
theorem lemma_37 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (B : TTree) (hB : B.IsTTimeTree T) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) *
        tInt (fun l => ediff (B.leafLaw (vz z) (parityLaw T s) l)
          (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l))) ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * T / 90)) := by sorry

end SqueezeSense
