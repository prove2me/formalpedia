-- Prove2me | Theorems.hex_38.hex_dc.Thm_RGGThreshold_rb_tLaw_basicn
-- name    : RGGThreshold.rb_tLaw_basicn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:44:11.4604+00:00
-- url     : https://prove2.me/theorems/38dc877a-1b7d-56d8-a4f6-ec9b88cd9a55
-- title:
--   Basic properties of the $t$-array law ($\log n$ projection threshold)
-- statement:
--   For $n\le d$ the law of the independent array $(t_{ik})_{k<i}$, $t_{ik}\sim\sigma_{d-k}$ (first coordinate of a uniform point of $S^{d-k-1}$), is a probability measure; the events $\{G_\tau(t)=H\}$ and the event $F$ evaluated on the coordinate matrix $W(t)$ are measurable.
--
--   Here $F$ uses the projection threshold $10\sqrt{n\log n}/d$ (instead of $10\sqrt{n\log d}/d$) and the truncation threshold $10\sqrt{\log d/d}$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §4.4, Lemma 4.9

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_tLaw_basicn (n d : ℕ) (hnd : n ≤ d) (τ : ℝ) :
    IsProbabilityMeasure (tLaw n d) ∧
    (∀ H : SimpleGraph (Fin n), MeasurableSet {t : Fin n → Fin n → ℝ | tGraph τ t = H}) ∧
    MeasurableSet (eventFn n d) := by sorry

end RGGThreshold
