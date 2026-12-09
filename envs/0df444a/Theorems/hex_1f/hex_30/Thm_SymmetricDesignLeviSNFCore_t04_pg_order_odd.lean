-- Prove2me | Theorems.hex_1f.hex_30.Thm_SymmetricDesignLeviSNFCore_t04_pg_order_odd
-- name    : SymmetricDesignLeviSNFCore.t04_pg_order_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:44:36.659879+00:00
-- url     : https://prove2.me/theorems/1f30dd87-b8ca-5802-a843-28e5c02caf1f
-- title:
--   T04 pg order odd (ARR-2026-5Y98B8VHFF8QCAZT)
-- statement:
--   Formalized theorem `SymmetricDesignLeviSNFCore.t04_pg_order_odd` from **Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical Groups, and Biplane Separation** (`ARR-2026-5Y98B8VHFF8QCAZT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Y98B8VHFF8QCAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical ", AIRR.SCIENCE record ARR-2026-5Y98B8VHFF8QCAZT, https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L30-L50

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem SymmetricDesignLeviSNFCore.t04_pg_order_odd (q : Nat) :
    pgOrder q % 2 = 1 := by sorry
