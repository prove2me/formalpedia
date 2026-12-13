-- Prove2me | solution 1 for RefractedLevy2010.Bridges.stableScaleLaplaceIdentification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:00.05429+00:00
-- url     : https://prove2.me/submissions/80770b9a-e2bb-455b-adb2-768250124a57

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_44.hex_ac.Thm_RefractedLevy2010_Bridges_mittagLefflerRealLaplace
import Theorems.hex_8d.hex_fa.Thm_RefractedLevy2010_Bridges_mittagLefflerRealDifferentiable

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped ENNReal Topology
noncomputable section

theorem solution (α c : ℝ) (hα : 1 < α) (hc : 0 < c)
    (ψ W : ℝ → ℝ) (hψ : ∀ θ ≥ (0:ℝ), ψ θ = θ^α+c*θ) (hW : IsScale ψ 0 W) :
    W = stableScale α c := by
  let β := α-1
  let V := stableScale α c
  have hβ : 0 < β := sub_pos.mpr hα
  have hML := (Bridges.mittagLefflerRealDifferentiable β hβ).continuous
  let S (t : ℝ) := (1-mittagLeffler β (-c*t^β))/c
  have hSc : Continuous S :=
    (continuous_const.sub (hML.comp (continuous_const.mul (Real.continuous_rpow_const hβ.le)))).div_const c
  have hVeq : EqOn V S (Ici 0) := fun t ht => if_neg (not_lt_of_ge ht)
  have hVc : ContinuousOn V (Ici 0) := hSc.continuousOn.congr hVeq
  let R : ℝ := c^(1/β)
  have hR : 0 < R := Real.rpow_pos_of_pos hc _
  have hRβ : R^β = c := by
    dsimp [R]
    rw [← Real.rpow_mul hc.le,one_div,inv_mul_cancel₀ hβ.ne',Real.rpow_one]
  have hExact := continuousOn_Ioi_eq_of_laplace_eq_signed W V R
    (hW.2.2.1.mono Ioi_subset_Ici_self) (hVc.mono Ioi_subset_Ici_self) (by
      intro θ hθR
      have hθ := hR.trans hθR
      have hθβ : 0 < θ^β := Real.rpow_pos_of_pos hθ _
      have hθc : |c| < θ^β := by
        rw [abs_of_pos hc,← hRβ]
        exact Real.rpow_lt_rpow hR.le hθR hβ
      have hψθ : 0 < ψ θ := by rw [hψ θ hθ.le]; positivity
      obtain ⟨hWi,hWf⟩ := hW.2.2.2.2 θ hθ.le hψθ
      obtain ⟨hLi,hLf⟩ := Bridges.mittagLefflerRealLaplace β c θ hβ hθ hθc
      have hEi : IntegrableOn (fun t : ℝ => Real.exp (-θ*t)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0
      have hEf : (∫ t in Ioi (0:ℝ),Real.exp (-θ*t)) = θ⁻¹ := by
        rw [integral_exp_mul_Ioi (neg_neg_of_pos hθ)]
        simp [div_eq_mul_inv]
      have he : EqOn (fun t => Real.exp (-θ*t)*V t)
          (fun t => (Real.exp (-θ*t)-Real.exp (-θ*t)*mittagLeffler β (-c*t^β))/c) (Ioi 0) := by
        intro t ht
        change Real.exp (-θ*t)*V t = (Real.exp (-θ*t)-Real.exp (-θ*t)*mittagLeffler β (-c*t^β))/c
        rw [hVeq (Ioi_subset_Ici_self ht)]
        dsimp only [S]
        ring
      have hVi := ((hEi.sub hLi).div_const c).congr
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun t ht => (he ht).symm)))
      refine ⟨hWi,hVi,?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi he,integral_div,integral_sub hEi hLi,hEf,hLf,hWf,
        hψ θ hθ.le,sub_zero]
      have hθpow : θ^α = θ*θ^β := by
        rw [show α = 1+β by dsimp [β]; ring,Real.rpow_add hθ,Real.rpow_one]
      rw [hθpow]
      have h1 : 1+c/(θ^β) ≠ 0 := by positivity
      have h2 : θ*θ^β+c*θ ≠ 0 := by positivity
      field_simp [h1,h2,hc.ne',hθ.ne',hθβ.ne']
      <;> ring)
  funext t
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact (hW.1 t ht).trans (if_pos ht).symm
  · subst t
    haveI : NeBot (𝓝[>] (0:ℝ)) := inferInstance
    exact tendsto_nhds_unique
      ((hW.2.2.1 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
      (((hVc 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr'
        ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).mono (fun x hx => (hExact x hx).symm)))
  · exact hExact t ht
