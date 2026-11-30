-- Prove2me | solution 1 for formB_test_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:38.756524+00:00
-- url     : https://prove2.me/submissions/f7635dc9-77ff-44d6-986b-881b7eb17290

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_e7.hex_49.Thm_formB_symm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {p q : ℂ → ℝ} (hp : p ∈ testFunctions (ball (0 : ℂ) 1))
    (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) : formB p q = formB q p :=
  formB_symm (test_memLp hp) hp.1.continuous.stronglyMeasurable (test_memLp hq)
    hq.1.continuous.stronglyMeasurable
