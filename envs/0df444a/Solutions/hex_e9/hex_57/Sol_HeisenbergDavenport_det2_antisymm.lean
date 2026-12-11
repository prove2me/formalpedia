-- Prove2me | solution 1 for HeisenbergDavenport.det2_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:01:23.063561+00:00
-- url     : https://prove2.me/submissions/4110b915-89af-4bc9-92d8-575092f60887

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (u v : HElem) : det2 u v = -det2 v u := by
  first
    | (unfold pInt; omega)
    | (have h : 2 * inv2 k = 1 + pInt k := by unfold inv2 pInt; omega
       rw [h, Int.add_emod_self])
    | (unfold det2; grind)
    | (cases u; simp only [hmul, hone, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩)
    | (cases u; cases v; cases w; simp only [hmul, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩)
    | (cases u; simp only [hmul, hone, det2]; grind)
