-- Prove2me | Theorems.hex_23.hex_7d.Thm_NonAbelianSidonDichotomy_dic_psidon_extension_iff
-- name    : NonAbelianSidonDichotomy.dic_psidon_extension_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:45:08.034111+00:00
-- url     : https://prove2.me/theorems/237d6fac-3e2f-5458-aa22-e15dbe5e4a27
-- title:
--   Dic psidon extension iff: Theorem 16: Exact Dicyclic P-Sidon Extension Biconditional (Theorem 4.1(3)):
-- statement:
--   Theorem 16: Exact Dicyclic P-Sidon Extension Biconditional (Theorem 4.1(3)):
--       (U, {v}) is P-Sidon in Dic(H, z) iff U is P-Sidon in H, z notin U*U, and
--       u1 * u2 != 1 for all distinct u1, u2 in U.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.dic_psidon_extension_iff` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L1597-L1686

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.dic_psidon_extension_iff {H : Type} [DecidableEq H] (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (U : H → Prop) (v : H) :
    IsPSidon (dicGenOps Hops z hz2) (fun p => (p.2 = false ∧ U p.1) ∨ p = (v, true)) ↔
      (IsPSidon Hops.toGroupOps U ∧
       (∀ u1 u2 : H, U u1 → U u2 → Hops.mul u1 u2 ≠ z) ∧
       (∀ u1 u2 : H, U u1 → U u2 → u1 ≠ u2 → Hops.mul u1 u2 ≠ Hops.one)) := by sorry
