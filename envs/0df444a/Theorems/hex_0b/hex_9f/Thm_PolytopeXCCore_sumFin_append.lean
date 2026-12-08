-- Prove2me | Theorems.hex_0b.hex_9f.Thm_PolytopeXCCore_sumFin_append
-- name    : PolytopeXCCore.sumFin_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:32:40.992655+00:00
-- url     : https://prove2.me/theorems/0b9f53e6-1c97-5acd-aaec-97a3abd8d7ef
-- title:
--   Sum Fin append (ARR-2026-6F2FCZYGK691XS5S)
-- statement:
--   Formalized theorem `PolytopeXCCore.sumFin_append` from **Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products** (`ARR-2026-6F2FCZYGK691XS5S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolytopeXCCore.lean` (`ARR-2026-6F2FCZYGK691XS5S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-6F2FCZYGK691XS5S, https://airr.science/papers/ARR-2026-6F2FCZYGK691XS5S/ (DOI: 10.5281/zenodo.24644613) â€” lean/PolytopeXCCore.lean#L23-L47

import Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S

open PolytopeXCCore

theorem PolytopeXCCore.sumFin_append {r1 r2 : Nat} (f : Fin (r1 + r2) → Int) :
    sumFin f =
      sumFin (fun k : Fin r1 => f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩) +
      sumFin (fun k : Fin r2 => f ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩) := by sorry
