-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassageKernelDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:54:19.507167+00:00
-- url     : https://prove2.me/submissions/780df401-6acf-4732-a931-9ad47c6bcafd

import Theorems.hex_84.hex_fc.Thm_Kyprianou_Ch05_stablePassageInnerTranslationV1
import Theorems.hex_f2.hex_45.Thm_Kyprianou_Ch05_stablePassageOuterReflectionV1
import Theorems.hex_13.hex_ca.Thm_Kyprianou_Ch05_stablePassageTonelliV1
import Theorems.hex_1b.hex_37.Thm_Kyprianou_Ch05_stablePassageDensityFactorV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Kyprianou.Ch05 Set Filter

theorem solution (alpha x : Real) (ha : 0 < alpha) (hb : alpha < 1) (hx : 0 < x) (A B : Set Real) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAs : A ⊆ Set.Ioi 0) (hBs : B ⊆ Set.Ioc 0 x) : jumpPotentialKernel (((volume : Measure Real).restrict (Set.Ioi 0)).withDensity (fun z : Real => ENNReal.ofReal (z ^ (alpha-1) / Real.Gamma alpha))) (((volume : Measure Real).restrict (Set.Ioi 0)).withDensity (fun z : Real => ENNReal.ofReal (z ^ (-1-alpha) / (-Real.Gamma (-alpha))))) x A B = ∫⁻ u in A, (∫⁻ y in B, ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) * (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) ∂volume) ∂volume := by
  classical
  let f : Real → ENNReal := fun v => ENNReal.ofReal (v ^ (alpha-1) / Real.Gamma alpha)
  let g : Real → ENNReal := fun z => ENNReal.ofReal (z ^ (-1-alpha) / (-Real.Gamma (-alpha)))
  let I : Real → ENNReal := fun y => ∫⁻ u in A, g (u+y) ∂volume
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hI : Measurable I :=
    (show Measurable (fun p : Real × Real => g (p.2+p.1)) by fun_prop).lintegral_prod_right'
  change jumpPotentialKernel ((volume.restrict (Ioi 0)).withDensity f)
    ((volume.restrict (Ioi 0)).withDensity g) x A B = _
  unfold jumpPotentialKernel
  calc
    _ = ∫⁻ v in Icc (0 : Real) x, (if x-v ∈ B then I (x-v) else 0)
        ∂((volume.restrict (Ioi 0)).withDensity f) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro v hv
      by_cases h : x-v ∈ B
      · simpa only [h, and_true, if_true, I] using
          stablePassageInnerTranslationV1 g hg (x-v) (sub_nonneg.mpr hv.2) A hA hAs
      · simp [h]
    _ = ∫⁻ y in B, f (x-y) * I y ∂volume :=
      stablePassageOuterReflectionV1 f I hf hI x B hB hBs
    _ = ∫⁻ u in A, ∫⁻ y in B, f (x-y) * g (u+y) ∂volume ∂volume :=
      stablePassageTonelliV1 f g hf hg x A B
    _ = _ := by
      apply setLIntegral_congr_fun hA
      intro u hu
      apply setLIntegral_congr_fun hB
      intro y hy
      exact stablePassageDensityFactorV1 alpha x u y ha hb (hBs hy).2
