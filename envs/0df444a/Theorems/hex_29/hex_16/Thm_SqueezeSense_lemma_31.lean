-- Prove2me | Theorems.hex_29.hex_16.Thm_SqueezeSense_lemma_31
-- name    : SqueezeSense.lemma_31
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:21.564748+00:00
-- url     : https://prove2.me/theorems/291678fe-71dc-50c1-bb02-cc359adbfbe8
-- title:
--   Lemma 31 — a unit-time tree cannot beat one observation of total strength one
-- statement:
--   Let $u$ be a node of a $T$-time tree with $\tau(u)=1$ and let $\mathcal U_u$ be its attached unit-time tree. Then
--   $$\big\|f^{(u)}\big\|_1\le\exp\Big(-\tfrac1{12}e^{-5z^2/2}\Big)\qquad\text{(H82)}.$$
--
--   Differences from the source:
--   - encoding: a node u of a T-time tree with τ(u) = 1 and its attached unit-time tree 𝒰_u → an arbitrary unit-time tree valid on [0, 1]; reason: the attached tree is a unit-time tree on [t, t+1]; validity and leaf densities are invariant under the time shift, so the two classes coincide
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 31, p. 72

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 31: for a node `u` of a `T`-time tree with `τ(u) = 1` and attached unit-time tree `𝒰_u`,
the local factor satisfies `‖f^{(u)}‖₁ ≤ exp(-(1/12) e^{-5z²/2})` (H82). -/
theorem lemma_31 (z : ℝ) (hz : 1 ≤ z) (U : UTree) (hU : U.Valid 1 1 0) :
    uInt (fun ys => ENNReal.ofReal (localF (pParityUnit (vz z) U) ys)) ≤
      ENNReal.ofReal (Real.exp (-(1 / 12) * Real.exp (-5 * z ^ 2 / 2))) := by sorry

end SqueezeSense
