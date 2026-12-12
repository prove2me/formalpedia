-- Prove2me | solution 1 for LogRankBarrierSharp.allDistinct_map_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:57:23.141391+00:00
-- url     : https://prove2.me/submissions/9077c7da-bbbe-47f7-9409-1c46ad84806e

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, allDistinct l = true → allDistinct (l.map f) = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [List.map, allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    constructor
    · cases hmem : (xs.map f).contains (f x) with
      | false => rfl
      | true =>
        exfalso
        have hex := List.contains_iff_exists_mem_beq.mp hmem
        rcases hex with ⟨y, hymem, hybeq⟩
        have hyf : f x = y := eq_of_beq hybeq
        rcases List.mem_map.mp hymem with ⟨z, hzmem, hzf⟩
        have hxz : x = z := hinj x z (hyf.trans hzf.symm)
        have hcont : xs.contains x = true :=
          List.contains_iff_exists_mem_beq.mpr ⟨z, hzmem, beq_iff_eq.mpr hxz⟩
        rw [hcont] at h
        cases h.1
    · exact ih h.2
