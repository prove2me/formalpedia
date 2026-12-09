-- Prove2me | Theorems.hex_18.hex_8c.Thm_DynApproxIdx_Main_snapshot_script_facts
-- name    : DynApproxIdx.Main.snapshot_script_facts
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:49:43.138629+00:00
-- url     : https://prove2.me/theorems/188c94f9-5a49-5030-a5f4-f6d39d03bab2
-- title:
--   Padded snapshot loading and selective replay preserve the external text
-- statement:
--   For a valid edit-and-query stream, start a copy at prefix $u$, load a snapshot padded to $s=\max(|T_u|,2^k)$, and remove the padding. In the next $r$ rounds keep every edit and begin keeping queries at prefix $v$. Whenever $u+r$ is within the input, this is a valid history $H$ and
--   $$s\le |H|\le 2s+r,\qquad T_{H,|H|}=T_{u+r}.$$
--   Its first $s$ operations are insertions. From that point each prefix size is either $s$ or a size attained by the external stream between $u$ and $u+r$. Every intermediate text length is at most the external maximum size, and every encoded word is bounded by the maximum of that size and the largest external instruction word.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Rebuilding and Length and history, lines 2240–2255 and 2270–2285.

import Definitions.hex_37.hex_e1.Def_DynApproxIdx_Main_SnapshotScript

namespace DynApproxIdx.Main

theorem snapshot_script_facts (k : ℕ) (σ : List Op) (hv : ValidSeq σ) (u v r : ℕ)
    (hr : u+r ≤ σ.length) : ScriptFacts k σ u r (copyScript k σ u v r) := by sorry

end DynApproxIdx.Main
