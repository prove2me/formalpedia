-- Prove2me | solution 1 for not_ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:25:56.176804+00:00
-- url     : https://prove2.me/submissions/cc1aa98f-1e47-43da-9623-a8fee49180e8

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_05.hex_2b.Thm_ici_cap_iio_empty

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (U : Set Real) (y : Real) (hu : IsOpen U) : (Ici y ≠ U) := by
  by_contra h
  rw [←h] at hu

  have h''' : IsClosed (Ici y) := by
      apply isClosed_Ici
  have ho : IsOpen (Ici y)ᶜ
  exact IsClosed.isOpen_compl
  have hr : IsPreconnected (univ : Set Real) := isPreconnected_univ
  let hr' := hr (Ici y) ((Ici y)ᶜ) hu ho
  have huniv : Ici y ∪ (Ici y)ᶜ = univ := union_compl_self (Ici y)
  rw [huniv] at hr'
  simp only [subset_refl, univ_inter, nonempty_Ici, compl_Ici, nonempty_Iio, forall_const] at hr'
  rw [ici_cap_iio_empty] at hr'
  apply Set.not_nonempty_empty
  exact hr'
