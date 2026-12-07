-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteFourier_mul_eq_finprod_localEpsilon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:30:09.243575+00:00
-- url     : https://prove2.me/submissions/a367acc2-5884-4ae6-99fe-3cbb1b822396

import Mathlib
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Theorems.hex_5a.hex_33.Thm_GroundTheory_Global_sqrt_natCast_prod
import Theorems.hex_77.hex_da.Thm_GroundTheory_Global_HeckeCharacter_finite_mulSupport_localComponent
import Theorems.hex_ad.hex_af.Thm_GroundTheory_Global_HeckeCharacter_toIdele_ofFinite_eq_finprod
import Theorems.hex_f0.hex_5b.Thm_GroundTheory_Global_HeckeCharacter_absNorm_conductor
import Theorems.hex_ce.hex_9c.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_finiteTestFun_inv_eq
import Theorems.hex_40.hex_c3.Thm_GroundTheory_Global_HeckeCharacter_localEpsilon_half_eq
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Automorphic_GodementSection_finiteComponent_awayPart
import Theorems.hex_5f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteAdele_local_awayIntegral
import Theorems.hex_19.hex_b6.Thm_GroundTheory_Automorphic_GodementSection_mem_awayIntegral
import Theorems.hex_ad.hex_ac.Thm_GroundTheory_Automorphic_GodementSection_partAt_mul_awayPart
import Theorems.hex_8a.hex_d4.Thm_GroundTheory_Automorphic_GodementSection_toIdele_ofFinite_partAt
import Theorems.hex_63.hex_1f.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_pos
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar adeleAtS awayIntegral mem_awayIntegral
  integral_finiteAdele_local_awayIntegral haarS partAt awayPart partAt_mul_awayPart
  toIdele_ofFinite_partAt finiteComponent_awayPart)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
variable {χ}
variable (χ)
open Classical
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {δ : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hδ : toFractionalIdeal (ofFinite δ) = idealUnit χ.conductor χ.conductor_ne_bot * differentUnit) :
    finiteFourier K χ.finiteTestFun ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) *
        (χ.toIdele (ofFinite δ) : ℂ) * (χ.discrNormConductor : ℂ) ^ (1 / 2 : ℂ) =
      ∏ᶠ v, localEpsilon (localChar χ v) (localAdelicChar K v) (1 / 2) := by
  set S := χ.conductorPrimes with hSdef
  set I : HeightOneSpectrum (𝓞 K) → ℂ := fun v ↦ ∫ y, χ.finiteTest v y *
    (localAdelicChar K v (((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v * y) : ℂ)
    ∂haarIntegers (v.adicCompletion K) with hIdef
  set s : HeightOneSpectrum (𝓞 K) → ℂ := fun v ↦
    (Real.sqrt ((Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal χ.conductor : ℕ) : ℝ) : ℂ) with hsdef
  set c : HeightOneSpectrum (𝓞 K) → ℂ := fun v ↦ if v ∈ S then s v * I v else 1 with hcdef
  have hc : (Function.mulSupport c).Finite := S.finite_toSet.subset fun v hv ↦ by
    by_contra h
    exact hv (if_neg h)
  have hcS : ∏ᶠ v, c v = ∏ v ∈ S, s v * I v := by
    rw [finprod_eq_prod_of_mulSupport_subset c (s := S) fun v hv ↦ by
      by_contra h
      exact hv (if_neg h)]
    exact Finset.prod_congr rfl fun v hv ↦ if_pos hv
  rw [finprod_congr (χ.localEpsilon_half_eq hδ),
    finprod_mul_distrib (χ.finite_mulSupport_localComponent δ) hc, ← χ.toIdele_ofFinite_eq_finprod δ,
    hcS, χ.finiteFourier_finiteTestFun_inv_eq hδ]

  have hd0 : (0 : ℝ) ≤ |(discr K : ℝ)| := abs_nonneg _
  have hA0 : (0 : ℝ) ≤ χ.discrNormConductor := χ.discrNormConductor_pos.le
  have hA : (χ.discrNormConductor : ℂ) ^ (1 / 2 : ℂ) =
      (Real.sqrt |(discr K : ℝ)| : ℂ) * ∏ v ∈ S, s v := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hA0,
      ← Real.sqrt_eq_rpow, discrNormConductor, Real.sqrt_mul hd0, χ.absNorm_conductor,
      sqrt_natCast_prod, Complex.ofReal_mul, Complex.ofReal_prod]
  have hdisc : (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℂ) * (Real.sqrt |(discr K : ℝ)| : ℂ) = 1 := by
    have hne : Real.sqrt |(discr K : ℝ)| ≠ 0 := by
      rw [Ne, Real.sqrt_eq_zero hd0, abs_eq_zero]
      exact_mod_cast discr_ne_zero K
    have h1 : (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℝ) = (Real.sqrt |(discr K : ℝ)|)⁻¹ := by
      rw [NNReal.coe_inv, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
    rw [show (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℂ) = ((((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℝ) : ℂ)
      from rfl, h1, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hne)]
  rw [hA, Finset.prod_mul_distrib, Finset.prod_coe_sort S I]
  linear_combination ((χ.toIdele (ofFinite δ) : ℂ) * (∏ v ∈ S, s v) * ∏ v ∈ S, I v) * hdisc
end GroundTheory.Global.HeckeCharacter
