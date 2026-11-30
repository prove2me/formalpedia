-- Prove2me | Theorems.hex_1c.hex_55.Thm_ChenWhitt93_JumpDiffusion_downScaled_at_nonjump
-- name    : ChenWhitt93.JumpDiffusion.downScaled_at_nonjump
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T10:58:01.484166+00:00
-- url     : https://prove2.me/theorems/1c552441-e930-5f9a-ba48-534c5758aa40
-- title:
--   Scaled cumulative downtime converges away from limiting outage epochs
-- statement:
--   Consider valid up and down durations for the sequence of networks indexed by $n$. Assume that the up durations divided by $n$ and the down durations divided by $\sqrt n$ converge coordinatewise to $u$ and $d$, respectively. For a station $j$ assume that the partial sums of $u_{j,k}$ diverge to infinity. At every fixed $t>0$ distinct from all limiting outage epochs $\sum_{k=0}^{m}u_{j,k}$, the scaled cumulative downtime satisfies
--   $$
--   \frac{D_j^n(nt)}{\sqrt n}\;\longrightarrow\;\widehat D_j(t).
--   $$
--   Here $\widehat D_j$ is the sum of the limiting down durations whose outage epochs are at or before $t$, as in (4.9).
-- source:
--   Chen and Whitt, Diffusion approximations for open queueing networks with service interruptions, Queueing Systems 13 (1993), pp. 348–349, Lemma 4.1 and its proof via (4.9)–(4.10). https://www.columbia.edu/~ww2040/Chen_Whitt_1993.pdf

import Mathlib
import Definitions.hex_b1.hex_5a.Def_ChenWhitt93_JumpDiffusion_HeavyTraffic

open Filter Topology MeasureTheory

namespace ChenWhitt93.JumpDiffusion

theorem downScaled_at_nonjump {J : ℕ} (I : ℕ → Interruptions J)
    (u d : Fin J → ℕ → ℝ) (hI : ∀ n, (I n).IsValid)
    (hconv : ∀ j k, Tendsto (fun n => (I n).up j k / (n : ℝ)) atTop (𝓝 (u j k)) ∧
      Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k)))
    (j : Fin J) (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop)
    (t : ℝ) (ht : 0 < t) (hcut : ∀ m, t ≠ ∑ k ∈ Finset.range (m + 1), u j k) :
    Tendsto (fun n => downScaled (I n) n t j) atTop (𝓝 (downHat u d t j)) := by sorry

end ChenWhitt93.JumpDiffusion
