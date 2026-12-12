-- Prove2me | Theorems.hex_07.hex_76.Thm_NonAbelianSidonDichotomy_dih_spsidon_bound_and_witness
-- name    : NonAbelianSidonDichotomy.dih_spsidon_bound_and_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:44:44.980868+00:00
-- url     : https://prove2.me/theorems/0776dd72-f0fb-54a5-98f8-4d71fefdab25
-- title:
--   Dih spsidon bound and witness: Theorem 12: SP-Sidon bound and witness on Dih(H) (Theorem 5.1(3) for Dih(H))
-- statement:
--   Theorem 12: SP-Sidon bound and witness on Dih(H) (Theorem 5.1(3) for Dih(H)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.dih_spsidon_bound_and_witness` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1295-L1347

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.dih_spsidon_bound_and_witness {H : Type} (Hops : AbGroupOps H) :
    (∀ (A : H × Bool → Prop), IsSPSidon (dihOps Hops) A →
      (∀ h1 h2, A (h1, false) → A (h2, false) → h1 = h2) ∧
      (∀ h1 h2, A (h1, true) → A (h2, true) → h1 = h2)) ∧
    (∀ h : H, Hops.mul h h ≠ Hops.one →
      IsSPSidon (dihOps Hops) (fun x => x = (h, false) ∨ x = (Hops.one, true))) := by sorry
