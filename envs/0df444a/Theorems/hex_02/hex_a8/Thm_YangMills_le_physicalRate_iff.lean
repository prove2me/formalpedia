-- Prove2me | Theorems.hex_02.hex_a8.Thm_YangMills_le_physicalRate_iff
-- name    : YangMills.le_physicalRate_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:09:34.706148+00:00
-- url     : https://prove2.me/theorems/02a8de6e-e16f-5ac6-ab11-d77d23864f66
-- title:
--   Positive-domain equivalence of a physical rate and a transfer bound
-- statement:
--   Let $r>0$ be a transfer-contraction ratio and let $a>0$ be a mesh size. Define the physical rate as $m(r,a)=(-\log r)/a$. For every real $\Delta$,
--
--   $$
--   \Delta\le m(r,a)\quad\Longleftrightarrow\quad r\le e^{-a\Delta}.
--   $$
--
--   The strict positivity hypotheses are essential: this statement deliberately avoids Lean’s total values $\log 0=0$ and division by zero. It converts a physical energy lower bound into the corresponding one-step transfer estimate, but supplies neither the estimate nor a spectral gap.
-- source:
--   Independent Scaling audit, accepted run smxo19367/m3, `ScalingAudit.lean` lines 39–52 and SCALING-AUDIT.md §6; local dense-diagonal note §2.1 Eq. (7). This is a positive-ratio bridge only, not a mass-gap assertion.

import Definitions.hex_96.hex_06.Def_YangMillsScaling_Defs
open Filter Topology
open YangMills

theorem YangMills.le_physicalRate_iff {r a Δ : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Δ ≤ physicalRate r a ↔ r ≤ Real.exp (-a * Δ) := by sorry
