-- Prove2me | solution 1 for Lu2026OA.construction_small
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:43:52.98424+00:00
-- url     : https://prove2.me/submissions/36fafc5b-57bc-4978-a653-2c2a4b23c027

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution :
    IsAdmissible (Lset 5) ∧ IsAdmissible (Lset 7) ∧ IsAdmissible (Lset 11) ∧
      IsAdmissible (Lset 13) ∧ IsAdmissible (Lset 17) ∧ IsAdmissible (Lset 19) ∧
      IsAdmissible (Lset 23) ∧ IsAdmissible (Lset 25) := by
  have adm_of : ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (L : Finset (Quad G)),
      (∀ e : Fin 11, ∀ y : G, (L.filter (fun q => form e q = y)).card = 1) → IsAdmissible L := by
    intro G _ _ L h e y
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (h e y)
    have ha' : a ∈ L.filter (fun q => form e q = y) := by rw [ha]; exact Finset.mem_singleton_self a
    rw [Finset.mem_filter] at ha'
    refine ⟨a, ha', fun q hq => ?_⟩
    have : q ∈ L.filter (fun q => form e q = y) := Finset.mem_filter.mpr hq
    rw [ha] at this; exact Finset.mem_singleton.mp this
  set_option maxRecDepth 100000 in
  exact ⟨adm_of _ (by decide +kernel), adm_of _ (by decide +kernel), adm_of _ (by decide +kernel), adm_of _ (by decide +kernel), adm_of _ (by decide +kernel), adm_of _ (by decide +kernel), adm_of _ (by decide +kernel), adm_of _ (by decide +kernel)⟩


