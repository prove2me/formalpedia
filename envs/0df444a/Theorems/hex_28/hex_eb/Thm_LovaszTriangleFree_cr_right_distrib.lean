-- Prove2me | Theorems.hex_28.hex_eb.Thm_LovaszTriangleFree_cr_right_distrib
-- name    : LovaszTriangleFree.cr_right_distrib
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:39:40.429254+00:00
-- url     : https://prove2.me/theorems/28eb2b12-417a-590f-b8f7-e45d7df36295
-- title:
--   Cr right distrib (ARR-2026-4JBKA025H7830A0G)
-- statement:
--   Formalized theorem `LovaszTriangleFree.cr_right_distrib` from **Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Minimality at n=40, and a Certified 36-Vertex Record** (`ARR-2026-4JBKA025H7830A0G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L163-L165

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.cr_right_distrib {R : Type} (C : CommRingLite R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by sorry
