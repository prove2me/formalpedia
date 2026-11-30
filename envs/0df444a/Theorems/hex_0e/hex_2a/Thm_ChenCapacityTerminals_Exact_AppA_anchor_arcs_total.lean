-- Prove2me | Theorems.hex_0e.hex_2a.Thm_ChenCapacityTerminals_Exact_AppA_anchor_arcs_total
-- name    : ChenCapacityTerminals.Exact.AppA.anchor_arcs_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:30:51.040945+00:00
-- url     : https://prove2.me/theorems/0e2a3957-4bca-58c8-a54d-3f44a4e1d6cc
-- title:
--   Proposition A.1: the anchor arcs into all target clusters total exactly $kA$
-- statement:
--   This is the value of the full target side in the proof of Proposition A.1 ("Unique optimum"): "All clusters together cost exactly $kA$ in anchor arcs."
--
--   The construction uses $c=64$ anchors $a_h$, indexed by the odd offsets $h=1,3,\dots,127$, and sets
--   $$z_h=d+h,\qquad W=\sum_h z_h,\qquad A=bW-c .$$
--   For each cluster $C_i$ and offset $h$ there is one arc $a_h\to C_i$ of capacity $bz_h-1$. Let $d,b\ge1$. Then:
--   1. Every anchor arc has positive capacity $bz_h-1\ge1$.
--   2. The anchor arcs into the $k$ clusters have total capacity
--   $$\sum_{i=1}^{k}\sum_h\big(bz_h-1\big)=k\,(bW-64)=kA .$$
--
--   Since every other arc into $S=\bigcup_iC_i$ starts inside $S$, the whole target side has value $\lambda=kA$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1: definitions z_h = d + h, W, A = bW - c, the anchor arcs of capacity b z_h - 1, and 'All clusters together cost exactly kA in anchor arcs'.

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppA

open Finset in
theorem anchor_arcs_total (k d b : ℕ) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    -- each cluster C_i receives, for each odd offset h = 2j+1 < 128, one anchor arc a_h → C_i of
    -- capacity b z_h - 1 with z_h = d + h; all other arcs into S = ⋃ C_i come from inside S.
    -- Summing over the k clusters gives exactly k A with W = Σ_h z_h and A = b W - c, c = 64.
    ((range k).sum fun _ => (range 64).sum fun j => b * (d + (2 * j + 1)) - 1) =
      k * (b * ((range 64).sum fun j => d + (2 * j + 1)) - 64) ∧
    -- and each anchor arc has positive capacity
    (∀ j < 64, 1 ≤ b * (d + (2 * j + 1)) - 1) := by sorry

end ChenCapacityTerminals.Exact.AppA
