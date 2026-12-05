-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.halfline_killed_density_starting_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:49:06.140631+00:00
-- url     : https://prove2.me/submissions/f662430c-c4db-42ad-aa4a-29b30187d83c

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The Laplace transform in the starting level of the half-line killed
potential density. This is the deterministic step for integrating a
lower exit by a jump against the negative jump tail. -/
theorem solution
    (ψ : ℝ → ℝ) (q : ℝ) (W : ℝ → ℝ) (hW : IsQScale ψ q W)
    (β y : ℝ) (hβ : Phi ψ q < β) (hy : 0 ≤ y) :
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * killedHalflineDensity ψ q W x y)
      (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ),
      Real.exp (-β * x) * killedHalflineDensity ψ q W x y ∂volume) =
      (Real.exp (-(Phi ψ q) * y) - Real.exp (-β * y)) / (ψ β - q) := by
  let f : ℝ → ℝ := fun x => Real.exp (-β * x) * W x
  let g : ℝ → ℝ := fun x => Real.exp (-β * x) * W (x - y)
  let hp := (hW.1.2.1.1 : 0 ≤ Phi ψ q)
  obtain ⟨hf, hLf⟩ := hW.2.2.2.2.2 β (hp.trans hβ.le) hβ
  have hfneg (z : ℝ) (hz : z < 0) : W z = 0 := hW.2.1 z hz
  have hs :
      (Ioi (0 : ℝ)).indicator g =ᵐ[volume]
        (fun x => Real.exp (-β * y) * (Ioi (0 : ℝ)).indicator f (x - y)) := by
    filter_upwards [volume.ae_ne y] with x hxy
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hn : x - y < 0 := sub_neg.mpr hlt
        have hnmem : x - y ∉ Ioi (0 : ℝ) := fun hmem => hn.not_ge hmem.le
        rw [indicator_of_notMem hnmem]
        simp [g, hfneg _ hn]
      · have hmem : x - y ∈ Ioi (0 : ℝ) := sub_pos.mpr hgt
        rw [indicator_of_mem hmem]
        dsimp [f, g]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
    · have hx' : x ∉ Ioi (0 : ℝ) := hx
      have hxy' : x - y ∉ Ioi (0 : ℝ) := by
        exact not_lt_of_ge (sub_nonpos.mpr ((le_of_not_gt hx).trans hy))
      rw [indicator_of_notMem hx', indicator_of_notMem hxy', mul_zero]
  have hfI : Integrable ((Ioi (0 : ℝ)).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hf
  have hfS : Integrable (fun x : ℝ => (Ioi (0 : ℝ)).indicator f (x - y)) volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-y)).integrable_comp_of_integrable hfI
  have hgI : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).1 ((hfS.const_mul _).congr hs.symm)
  have hLg : (∫ x in Ioi (0 : ℝ), g x ∂volume) =
      Real.exp (-β * y) * (∫ x in Ioi (0 : ℝ), f x ∂volume) := by
    rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hs, integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    congr 1
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self
      ((Ioi (0 : ℝ)).indicator f) (-y)
  have hK (x : ℝ) :
      Real.exp (-β * x) * killedHalflineDensity ψ q W x y =
        Real.exp (-(Phi ψ q) * y) * f x - g x := by
    simp only [killedHalflineDensity, f, g]
    ring
  simp_rw [hK]
  have hfi := hf.const_mul (Real.exp (-(Phi ψ q) * y))
  refine ⟨hfi.sub hgI, ?_⟩
  rw [integral_sub hfi hgI, integral_const_mul, hLg]
  change _ = _
  rw [hLf]
  simp only [div_eq_mul_inv]
  ring
