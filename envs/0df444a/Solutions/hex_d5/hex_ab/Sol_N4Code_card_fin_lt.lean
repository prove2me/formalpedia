-- Prove2me | solution 1 for N4Code.card_fin_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:16:27.878068+00:00
-- url     : https://prove2.me/submissions/a96e6757-83ba-4894-b5fe-87a426695be4

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {m n : ℕ} (h : m ≤ n) :
    (Finset.univ.filter (fun t : Fin n => t.val < m)).card = m := by
  let f : Fin m → Fin n := fun i => ⟨i.val, by omega⟩
  have hbij : (Finset.univ.filter (fun t : Fin n => t.val < m)) =
      (Finset.univ : Finset (Fin m)).map ⟨f, by
        intro a b hab
        apply Fin.ext
        have hv := congrArg Fin.val hab
        simpa [f] using hv⟩ := by
    ext t
    constructor
    · intro ht
      have ht' : t.val < m := by simpa using ht
      have hmem : ⟨t.val, ht'⟩ ∈ (Finset.univ : Finset (Fin m)) := by simp
      refine Finset.mem_map.mpr ⟨⟨t.val, ht'⟩, hmem, ?_⟩
      apply Fin.ext
      change (f ⟨t.val, ht'⟩).val = t.val
      simp [f]
    · intro hm
      rw [Finset.mem_map] at hm
      rcases hm with ⟨i, hi, hti⟩
      have hv : i.val = t.val := by
        change (f i).val = t.val
        exact congrArg Fin.val hti
      have hlt : t.val < m := by
        rw [← hv]
        exact i.isLt
      simp [hlt]
  rw [hbij, Finset.card_map]
  simp
end N4Code
