-- Prove2me | Theorems.hex_33.hex_f2.Thm_DynApproxIdx_Main_retirement_sweep_budget
-- name    : DynApproxIdx.Main.retirement_sweep_budget
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:20:47.66901+00:00
-- url     : https://prove2.me/theorems/33f24b0c-2694-50d7-a758-a78eaa5ebdf0
-- title:
--   A retired copy can be erased over the following phase within its fixed-scale budgets
-- statement:
--   At an external phase boundary $u$ let $b$ be the scale of the retiring live copy and $t$ the new scale. Put $q=\lceil t/8\rceil$ and $W(s)=c^k(\log_2 s)^{k+e}/k!$ with $c>1$. If an arena has $m\le H(1+b+KbW(b))$ slots, there is a uniform constant $E$, independent of the stream, $k$, and the boundary, such that
--   $$m\le EtW(t),\qquad 1+\lfloor m/q\rfloor\le (1+8E)W(t).$$
--   Erasing up to this quota of remaining slots in order per round finishes by round $q$. Every round advances the cursor monotonically by at most the quota. These bounds cover storage persisting after a promotion and the time needed to release it.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Phase geometry and running time, lines 2270–2303. The cleanup schedule is an additional implementation argument for the nonzero-cell convention.

import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep

namespace DynApproxIdx.Main

theorem retirement_sweep_budget (c : ℝ) (e : ℕ) (hc : 1 < c) (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (σ : List Op), ValidSeq σ →
      ∀ u ≤ σ.length, ∀ m : ℕ,
      let b := retiringScale k σ u
      let t := prefixSize k σ u
      let q := phaseLength t
      (m : ℝ) ≤ H*(1+b+K*b*scaleWork c e k b) →
      (m : ℝ) ≤ E*t*scaleWork c e k t ∧
      (sweepQuota m q : ℝ) ≤ (1+8*E)*scaleWork c e k t ∧
      sweptSlots m q q = m ∧ ∀ r, sweptSlots m q r ≤ sweptSlots m q (r+1) ∧
        sweptSlots m q (r+1) - sweptSlots m q r ≤ sweepQuota m q := by sorry

end DynApproxIdx.Main
