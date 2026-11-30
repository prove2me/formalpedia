-- Prove2me | solution 1 for formB_add_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:37.293398+00:00
-- url     : https://prove2.me/submissions/d1494d92-35f1-4aa8-8cea-ecb708fdb684

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_c9.hex_eb.Thm_DiskNice_integrableOn_ball_of_continuousOn
public import Theorems.hex_b5.hex_df.Thm_greenPot_test
public import Theorems.hex_47.hex_cd.Thm_formB_test_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {p r q : ℂ → ℝ} (hp : p ∈ testFunctions (ball (0 : ℂ) 1))
    (hr : r ∈ testFunctions (ball (0 : ℂ) 1)) (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) (s : ℝ) :
    formB (fun x => p x + s * r x) q = formB p q + s * formB r q := by
  rw [formB_test_eq hq, formB_test_eq hq, formB_test_eq hq]
  have hc := (greenPot_test hq).1.continuousOn
  have i1 : IntegrableOn (fun x => p x * greenPot q x) (ball (0 : ℂ) 1) :=
    DiskNice.integrableOn_ball_of_continuousOn (hp.1.continuous.continuousOn.mul hc)
  have i2 : IntegrableOn (fun x => r x * greenPot q x) (ball (0 : ℂ) 1) :=
    DiskNice.integrableOn_ball_of_continuousOn (hr.1.continuous.continuousOn.mul hc)
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul s)]
  congr 1; funext x; ring
