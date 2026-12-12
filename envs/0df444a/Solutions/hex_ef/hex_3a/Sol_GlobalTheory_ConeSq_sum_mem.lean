-- Prove2me | solution 1 for GlobalTheory.ConeSq.sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:12:23.291449+00:00
-- url     : https://prove2.me/submissions/632ec3f2-5a58-424e-9c7b-9eef34007efe

import Definitions.hex_dc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDef

set_option autoImplicit false

open GlobalTheory.ConeSq

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem solution {S : Finset (ι → ℤ)} {κ : Type} (s : Finset κ) {f : κ → Matrix ι ι ℝ}
    (h : ∀ k ∈ s, f k ∈ cone S) : ∑ k ∈ s, f k ∈ cone S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    simp
  | @insert k s hk ih =>
    obtain ⟨a, ha, hka⟩ := h k (Finset.mem_insert_self k s)
    obtain ⟨b, hb, hsb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨fun l => a l + b l, fun l => add_nonneg (ha l) (hb l), ?_⟩
    rw [Finset.sum_insert hk, hka, hsb]
    simp only [add_smul, Finset.sum_add_distrib]
