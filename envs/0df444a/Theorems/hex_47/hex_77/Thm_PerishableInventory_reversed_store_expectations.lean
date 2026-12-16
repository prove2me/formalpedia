-- Prove2me | Theorems.hex_47.hex_77.Thm_PerishableInventory_reversed_store_expectations
-- name    : PerishableInventory.reversed_store_expectations
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:50:38.321162+00:00
-- url     : https://prove2.me/theorems/477713be-6803-57c5-a5e6-64b38513c1ba
-- title:
--   Lemma 2, Step 3: expectations of the reversed store's expiry and marks
-- statement:
--   Let a stationary admissible policy have stock $Y_t\in[0,z^*]$ in every period, fix $L\ge m$, $k=L-m+1$, $H_L(s)=\mathbb E P_L(s)/k$ and $0\le s\le r\le z^*$, and let $R_t$ and $M_t$ be the reversed store's expiry and mark on date $t$ for the policy's demands $D_0,\dots,D_{L-1}$, as in the item `reversed_store_joint_charge`. Then $\sum_{t<L}\big[R_t\mathbf 1_{\{Y_t\ge r\}}+M_t\min\{(Y_t-s)^+,r-s\}\big]$ is integrable and
--
--   $$\mathbb E\sum_{t<L}\Big[R_t\mathbf 1_{\{Y_t\ge r\}}+M_t\min\{(Y_t-s)^+,r-s\}\Big]=k\Big[H_L(s)\,\mathbb P(Y_0\ge r)+H'_{L,+}(s)\,\mathbb E\min\{(Y_0-s)^+,r-s\}\Big],$$
--
--   where $H'_{L,+}$ is the right derivative. This is Step 3 of the proof of Lemma B.1 in the source paper: $R_t$ and $M_t$ depend only on $D_t,\dots,D_{L-1}$, so they are independent of $Y_t$; their sums are $P_L(s)$ and its right derivative; dominated convergence gives $\mathbb E\sum_tM_t=kH'_{L,+}(s)$; and stationarity gives $\mathbb P(Y_t\ge r)=\mathbb P(Y_0\ge r)$ and the same for the other term.
--
--   **Formalization Note** Notation as in Lemma B.1 (`expiry_at_and_above_fixed_level`): the policy is a `StationaryPolicy μ m`, $Y_t$ is `π.stock t`, $H_L$ is passed as `H` with its defining equation, and $H'_{L,+}(s)$ is `derivWithin H (Set.Ici s) s`. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and $h>0$, $p>0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix B.1, proof of Lemma B.1, Step 3, p. ec8.

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem reversed_store_expectations (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (L : ℕ) (hL : m ≤ L) (H : ℝ → ℝ)
    (hH : ∀ u : ℝ, H u =
      (∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => u) ∂π.P) / ((L - m + 1 : ℕ) : ℝ))
    (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ nvTarget μ h p) :
    Integrable (fun ω => ∑ t ∈ Finset.range L,
        (reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s *
            (if r ≤ π.stock (t : ℤ) ω then 1 else 0) +
          reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) *
            min (max 0 (π.stock (t : ℤ) ω - s)) (r - s))) π.P ∧
      ∫ ω, ∑ t ∈ Finset.range L,
          (reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s *
              (if r ≤ π.stock (t : ℤ) ω then 1 else 0) +
            reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) *
              min (max 0 (π.stock (t : ℤ) ω - s)) (r - s)) ∂π.P
        = ((L - m + 1 : ℕ) : ℝ) * (H s * (π.P {ω | r ≤ π.stock 0 ω}).toReal +
            derivWithin H (Set.Ici s) s * ∫ ω, min (max 0 (π.stock 0 ω - s)) (r - s) ∂π.P) := by sorry

end PerishableInventory
