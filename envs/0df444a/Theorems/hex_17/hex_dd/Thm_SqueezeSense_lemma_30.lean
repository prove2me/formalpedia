-- Prove2me | Theorems.hex_17.hex_dd.Thm_SqueezeSense_lemma_30
-- name    : SqueezeSense.lemma_30
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:00.877338+00:00
-- url     : https://prove2.me/theorems/17ddda32-871b-58ec-8960-5b9b2160a85d
-- title:
--   Lemma 30 — leafwise factorization for CV Learning Parity
-- statement:
--   Let $\mathcal T$ be a $T$-time tree. For every node $u$ define the local factor $f^{(u)}$ by (H76), from the local laws $p^{(u)}_\xi$ of (H74) (for $\tau(u)=1$, the attached unit-time tree's leaf density with bin value $\xi$). Then for every leaf $l$,
--   $$\mathbb E_{s\neq0}\big|P_s(l)-P_0(l)\big|\le\frac{1}{1-2^{-T}}\prod_{i=1}^{N(l)}f^{(u^{(l)}_{i-1})}\big(y^{(l)}_i\big)\qquad\text{(H77)},$$
--   where $P_s(l)$ is the leaf probability (density) when the block is uniform on $C_s$.
--
--   Differences from the source:
--   - encoding: leaf probabilities P(l) of trees whose outcomes are continuous ('sums read as integrals') → leaf densities on the transcript space, i.e. the disjoint union over lengths of products of Lebesgue measures on ℝ² (coin outcomes: density 1 on [0,1]²); a T-time tree's unit node outcome is the attached unit-time tree's transcript; reason: this is the paper's own reading ('when the leaf space has continuous components, the sum is understood as the corresponding integral')
--   - generalization: trees whose nodes prescribe experiments only → trees that may also contain coin nodes (a signal-independent uniform sample of [0,1]²); reason: covers the internal randomness needed by Lemma 24's simulation; the coin-free trees are the paper's trees, so the statement specializes to the source
--   - encoding: total variation distances, L¹ norms and expectations as real numbers → values in ℝ≥0∞ (Lebesgue integrals of non-negative functions), compared with ENNReal.ofReal of the paper's bound; reason: avoids junk values of real integrals; the paper's quantities are finite and equal
-- source:
--   arXiv:2609.38678v1, Lemma 30, p. 70

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 30: for a `T`-time tree `𝒯` of the CV Learning Parity analysis and every transcript
(leaf) `l`, `E_{s≠0} |P_s(l) - P_0(l)| ≤ (1 - 2^{-T})^{-1} Π_i f^{(u_{i-1})}(y_i)` (H77), where
`P_s` is the leaf density when the block is uniform on `C_s` and `f^{(u)}` is the local factor
(H76) of the node `u`. -/
theorem lemma_30 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (B : TTree) (hB : B.IsTTimeTree T)
    (l : List TOut) :
    avgNonzero (T := T) (fun s =>
        ediff (B.leafLaw (vz z) (parityLaw T s) l) (B.leafLaw (vz z) (parityLaw T (zeroStr T)) l)) ≤
      ENNReal.ofReal (1 / (1 - (2 : ℝ)⁻¹ ^ T) * B.fProd (vz z) l) := by sorry

end SqueezeSense
