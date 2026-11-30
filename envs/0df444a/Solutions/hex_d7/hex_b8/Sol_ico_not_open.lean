-- Prove2me | solution 1 for ico_not_open
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:24:47.89846+00:00
-- url     : https://prove2.me/submissions/a2bd1d97-74ce-4579-a504-9c84619800e3

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_3e.hex_bf.Thm_ioc_not_open

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (x y  : Real) (hxy : x < y) : ¬ IsOpen (Ico x y) := by
  have hxy' : -y < -x := neg_lt_neg_iff.mpr hxy
  have hn := ioc_not_open (-y) (-x) hxy'

  let f : Real → Real := fun x => - x
  let fb : Bijective f := ⟨ neg_injective, neg_surjective ⟩
  let fe := Equiv.ofBijective f fb
  have fc : Continuous fe := continuous_neg
  have fo : IsOpenMap fe := isOpenMap_neg ℝ
  have fh : Homeomorph Real Real
  apply Equiv.toHomeomorphOfContinuousOpen
  exact fc
  exact fo

  by_contra h

  have p := fo (Ico x y) h
  have he : fe '' (Ico x y) = Ioc (-y) (-x)
  · ext t

    have ht : ∀ s : Real, fe.symm (-s) = s := fun s => Equiv.ofBijective_symm_apply_apply f fb s
    have ht' := ht (-t)
    simp only [neg_neg] at ht'

    simp only [mem_image_equiv, mem_Ico, mem_Ioc]
    apply Iff.intro
    simp only [and_imp]
    intro h1
    intro h2
    constructor
    rw [ht'] at h1
    rw [ht'] at h2
    linarith

    rw [ht'] at h1
    rw [ht'] at h2
    linarith

    simp only [and_imp]
    intro h1 h2
    rw [ht']
    constructor
    linarith
    linarith
  · rw [he] at p
    exact hn p
