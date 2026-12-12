-- Prove2me | Theorems.hex_1a.hex_92.Thm_NonAbelianSidonDichotomy_allUpTo_iff
-- name    : NonAbelianSidonDichotomy.allUpTo_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:43:21.744064+00:00
-- url     : https://prove2.me/theorems/1a92d010-b878-5225-8106-1cd6d665d935
-- title:
--   All Up To iff (ARR-2026-6FBAMYYPW39E3VW3)
-- statement:
--   Formalized theorem `NonAbelianSidonDichotomy.allUpTo_iff` from **Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Product-Sidon-Trivial Groups** (`ARR-2026-6FBAMYYPW39E3VW3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L200-L218

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.allUpTo_iff {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      allUpTo P k hk = true ↔ ∀ (i : Nat) (hi : i < k), P ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = true := by sorry
