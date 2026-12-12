-- Prove2me | solution 1 for AffineStorage.Ruin.ide_terms_integrable
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-12T04:28:21.442382+00:00
-- url     : https://prove2.me/submissions/3754cd95-abfa-4233-8c0d-08c76df5c895

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology

namespace AffineStorage.Ruin

/-! # `ide_terms_integrable` — well-definedness of the three integrals of IDE (4)

This file proves the registered child `AffineStorage.Ruin.ide_terms_integrable`
(theorem id `c4ded521-13c7-5a7e-a028-a4e67bb89acf`) **complete and axiom-clean**, under the local name
`ide_terms_integrable_proof` (distinct name so it never collides with the platform stub
mirror). Hypotheses `hmeas`/`hbdd` are exactly the outputs R1/R2 of the sibling leaf
`phi_infty_eq_rho_zero` attack (`attempt_root_push/phi/`). -/

theorem ide_terms_integrable_proof (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (x : ℝ) (hx : 0 < x)
    (hmeas : Measurable (rho B P))
    (hbdd : ∀ y, 0 < y → |rho B P y| ≤ 1) :
    IntegrableOn (fun y => P.d y * rho B P (x - y)) (Set.Ioc 0 x) ∧
    IntegrableOn (fun y => P.d y * Real.exp (-(P.β * (y - x))) * Real.exp (-(P.γ * x)))
        (Set.Ioi x) ∧
    IntegrableOn (fun y => P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y)) (Set.Ioi 0) := by
  obtain ⟨_hp, _hr, _hlp, _hlm, hmu, _hnu, _ha, hb, hg, hdmeas, hdnonneg, _hdzero, hdint⟩ := hS
  -- The claim density is integrable on `(0, ∞)`: it is measurable and its integral is `1 ≠ 0`
  -- (mathlib's Bochner integral is `0` for non-integrable functions, `integral_undef`).
  have hdg : IntegrableOn P.d (Set.Ioi (0 : ℝ)) := by
    by_contra h
    have h0 : ∫ y in Set.Ioi (0 : ℝ), P.d y = 0 := integral_undef h
    rw [hdint] at h0
    exact one_ne_zero h0
  -- A singleton is null for the real Lebesgue measure.
  have hnx : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by
    rw [ae_iff]
    simpa using Real.volume_singleton x
  refine ⟨?_, ?_, ?_⟩
  · -- Term 1: `d(y) ϱ(x-y)` on `(0, x]`, dominated by `d`.
    have hsub : Set.Ioc (0 : ℝ) x ⊆ Set.Ioi (0 : ℝ) := fun _ hy => hy.1
    refine (hdg.mono_set hsub).mono' (f := fun y => P.d y * rho B P (x - y)) ?_ ?_
    · exact (hdmeas.mul (hmeas.comp (by fun_prop))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hnx] with y hy
      intro hyx
      -- `hy : y ≠ x` (null-set exclusion), `hyx : 0 < y ∧ y ≤ x`, hence `0 < x - y`
      have hxy : 0 < x - y := sub_pos.mpr (lt_of_le_of_ne hyx.2 hy)
      calc ‖P.d y * rho B P (x - y)‖
          = P.d y * |rho B P (x - y)| := by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hdnonneg y)]
        _ ≤ P.d y := mul_le_of_le_one_right (hdnonneg y) (hbdd (x - y) hxy)
  · -- Term 2: `d(y) e^{-β(y-x)} e^{-γx}` on `(x, ∞)`, dominated by `d` (exponentials ≤ 1).
    have hdom2 : IntegrableOn P.d (Set.Ioi (x : ℝ)) :=
      hdg.mono_set (Set.Ioi_subset_Ioi hx.le)
    refine Integrable.mono' (μ := volume.restrict (Set.Ioi (x : ℝ)))
      (f := fun y => P.d y * Real.exp (-(P.β * (y - x))) * Real.exp (-(P.γ * x)))
      hdom2 ?_ ?_
    · have h1 : Measurable (fun y : ℝ => -(P.β * (y - x))) := by fun_prop
      have h2 : Measurable (fun y : ℝ => Real.exp (-(P.β * (y - x)))) := Real.measurable_exp.comp h1
      have h3 : Measurable (fun y : ℝ => Real.exp (-(P.γ * x))) :=
        Real.measurable_exp.comp measurable_const
      exact ((hdmeas.mul h2).mul h3).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall (fun y => ?_)
      intro hy
      -- `hy : y ∈ Ioi x`, i.e. `x < y`
      have hy' : x < y := hy
      have he1 : Real.exp (-(P.β * (y - x))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have he2 : Real.exp (-(P.γ * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc ‖P.d y * Real.exp (-(P.β * (y - x))) * Real.exp (-(P.γ * x))‖
          = P.d y * Real.exp (-(P.β * (y - x))) * Real.exp (-(P.γ * x)) := by
            have hnorm : ‖(P.d y * Real.exp (-(P.β * (y - x))) * Real.exp (-(P.γ * x)) : ℝ)‖
                = ‖P.d y‖ * ‖Real.exp (-(P.β * (y - x)))‖ * ‖Real.exp (-(P.γ * x))‖ := by
              simp only [norm_mul]
            rw [hnorm]
            simp only [Real.norm_eq_abs, abs_of_nonneg (hdnonneg y),
              abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ P.d y * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left he1 (hdnonneg y)) he2
              (le_of_lt (Real.exp_pos _)) (mul_nonneg (hdnonneg y) zero_le_one)
        _ = P.d y := by ring
  · -- Term 3: `μ e^{-μy} ϱ(x+y)` on `(0, ∞)`, dominated by the integrable `μ e^{-μy}`.
    have hdom3 : IntegrableOn (fun y : ℝ => P.μ * Real.exp (-(P.μ * y))) (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_exp_mul_Ioi (a := -P.μ) (by linarith) (0 : ℝ)
      have h2 : Integrable (fun z : ℝ => P.μ * Real.exp (-(P.μ * z)))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
        simpa only [neg_mul] using h.const_mul P.μ
      exact h2
    refine Integrable.mono' (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun y => P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y)) hdom3 ?_ ?_
    · exact ((measurable_const.mul (Real.measurable_exp.comp (by fun_prop : Measurable (fun y : ℝ => -(P.μ * y))))).mul
        (hmeas.comp (by fun_prop : Measurable (fun y : ℝ => x + y)))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall (fun y => ?_)
      intro hy
      -- `hy : y ∈ Ioi 0`, i.e. `0 < y`, hence `x + y > 0`
      have hy' : 0 < y := hy
      have hxy : 0 < x + y := by linarith
      calc ‖P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y)‖
          = P.μ * Real.exp (-(P.μ * y)) * |rho B P (x + y)| := by
            have hnorm : ‖(P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y) : ℝ)‖
                = ‖(P.μ : ℝ)‖ * ‖Real.exp (-(P.μ * y))‖ * ‖rho B P (x + y)‖ := by
              simp only [norm_mul]
            rw [hnorm]
            simp only [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hmu),
              abs_of_pos (Real.exp_pos _)]
        _ ≤ P.μ * Real.exp (-(P.μ * y)) * 1 :=
            mul_le_mul_of_nonneg_left (hbdd (x + y) hxy) (by positivity)
        _ = P.μ * Real.exp (-(P.μ * y)) := by ring

end AffineStorage.Ruin
/-! ### Root-level extraction alias (platform /verify extracts bare root `solution`) -/

open MeasureTheory ProbabilityTheory Filter Topology
open AffineStorage.Ruin

theorem solution (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (x : ℝ) (hx : 0 < x)
    (hmeas : Measurable (rho B P))
    (hbdd : ∀ y, 0 < y → |rho B P y| ≤ 1) :
    IntegrableOn (fun y => P.d y * rho B P (x - y)) (Set.Ioc 0 x) ∧
    IntegrableOn (fun y => P.d y * Real.exp (-(P.β * (y - x))) * Real.exp (-(P.γ * x)))
        (Set.Ioi x) ∧
    IntegrableOn (fun y => P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y)) (Set.Ioi 0) :=
  @AffineStorage.Ruin.ide_terms_integrable_proof P hS Ω _ B x hx hmeas hbdd
