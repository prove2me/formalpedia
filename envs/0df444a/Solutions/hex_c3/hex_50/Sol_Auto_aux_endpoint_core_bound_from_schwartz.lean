-- Prove2me | solution 1 for Auto.aux_endpoint_core_bound_from_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:26:56.506278+00:00
-- url     : https://prove2.me/submissions/3fd7c72b-8c92-4fb4-a927-43e1eb9c119b

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_b2.hex_0b.Thm_Auto_RawStability_aux_eLpNorm_sq_endpointLpCMLM_eq_complexEndpointEnergy
public import Theorems.hex_f6.hex_06.Thm_Auto_RawStability_aux_complexEndpointEnergy_congr_ae
public import Theorems.hex_0c.hex_ee.Thm_Auto_aux_packedCMLM_sharp_endpoint_sq_bound
public import Theorems.hex_bf.hex_be.Thm_Auto_aux_generic_core_endpoint_bound
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hpsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (π : Equiv.Perm (Fin n))
    (hqsum : ∑ i, (mainEndpointExponent n (π i))⁻¹ = (2 : ENNReal)⁻¹)
    (hreal : ∀ f : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2)
    (g : Fin n → SimpleFunc (rteRealVector n) ℂ)
    (hg : ∀ i, Integrable (g i : rteRealVector n → ℂ) volume) :
    ‖RawStability.aux_endpointLpCMLM p hp_top hpsum t htpos
        (fun i ↦ ((SimpleFunc.memLp_iff_integrable
          (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p i))) (hp_top i)).mpr
            (hg i)).toLp (g i))‖ₑ ^ 2 ≤
      ENNReal.ofReal (C_interpolated_real_variable_estimate n * jumpGrowth n J) *
        ∏ i, eLpNorm (g i : rteRealVector n → ℂ)
          (mainEndpointExponent n (π i)) volume ^ 2 := by
  let q : Fin n → ENNReal := fun i ↦ mainEndpointExponent n (π i)
  let : ∀ i, Fact (1 ≤ q i) := fun i ↦ ⟨by
    dsimp [q, mainEndpointExponent]
    exact one_le_pow₀ (by norm_num)⟩
  have hq_top : ∀ i, q i ≠ ∞ := by
    intro i
    dsimp [q, mainEndpointExponent]
    exact ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hqsum' : ∑ i, (q i)⁻¹ = (2 : ENNReal)⁻¹ := by
    simpa only [q] using hqsum
  have hC : 0 < C_interpolated_real_variable_estimate n := by
    unfold C_interpolated_real_variable_estimate
    positivity
  have hG : 0 < jumpGrowth n J := by
    unfold jumpGrowth
    apply Real.rpow_pos_of_pos
    exact_mod_cast hJ
  have hK : 0 ≤ C_interpolated_real_variable_estimate n * jumpGrowth n J :=
    (mul_pos hC hG).le
  have hpacked : ∀ f : Fin n → SchwartzMap (rteRealVector n) ℂ,
      eLpNorm ((RawStability.aux_endpointLpCMLM q hq_top hqsum' t htpos
        (fun i ↦ (f i).toLp (q i) volume) :
        Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
          (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) 2
          ((Measure.count : Measure (Fin J)).prod volume) ^ 2 =
        complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) := by
    intro f
    calc
      eLpNorm ((RawStability.aux_endpointLpCMLM q hq_top hqsum' t htpos
          (fun i ↦ (f i).toLp (q i) volume) :
          Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
            (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) 2
            ((Measure.count : Measure (Fin J)).prod volume) ^ 2 =
          complexEndpointEnergy J t unitIntervalKernel
            (fun i x ↦ ((f i).toLp (q i) volume : rteRealVector n → ℂ) x) :=
        RawStability.aux_eLpNorm_sq_endpointLpCMLM_eq_complexEndpointEnergy q hq_top hqsum'
          t htpos (fun i ↦ (f i).toLp (q i) volume)
      _ = complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) :=
        RawStability.aux_complexEndpointEnergy_congr_ae t htpos _ _
          (fun i ↦ MemLp.coeFn_toLp ((f i).memLp (q i) volume))
  have hsharp : ∀ r : (i : Fin n) → Lp ℂ (q i) (volume : Measure (rteRealVector n)),
      ‖RawStability.aux_endpointLpCMLM q hq_top hqsum' t htpos r‖ ^ 2 ≤
        (C_interpolated_real_variable_estimate n * jumpGrowth n J) *
          ∏ i, ‖r i‖ ^ 2 := by
    simpa only [q] using aux_packedCMLM_sharp_endpoint_sq_bound hn hJ t htpos q hq_top
      π (by rfl) (RawStability.aux_endpointLpCMLM q hq_top hqsum' t htpos) hpacked hreal
  simpa only [q] using aux_generic_core_endpoint_bound p q hp_top hq_top hpsum hqsum'
    t htpos (C_interpolated_real_variable_estimate n * jumpGrowth n J) hK g hg hsharp
end Auto
