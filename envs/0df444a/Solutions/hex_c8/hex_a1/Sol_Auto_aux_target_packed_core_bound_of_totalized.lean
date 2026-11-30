-- Prove2me | solution 1 for Auto.aux_target_packed_core_bound_of_totalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:20:24.219643+00:00
-- url     : https://prove2.me/submissions/a9b464ae-8e7e-4640-944c-9b6b0ff85ccf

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
public import Theorems.hex_ad.hex_54.Thm_Auto_aux_extendLpCMLMToSimpleFuncIntegrable_apply_of_integrable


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
    {n J : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (D : ℝ)
    (hsimple : ∀ g : Fin n → SimpleFunc (rteRealVector n) ℂ,
      (∀ i, Integrable (g i : rteRealVector n → ℂ) volume) →
        ‖Auto.aux_extendLpCMLMToSimpleFuncIntegrable
          p volume hp_top (RawStability.aux_endpointLpCMLM p hp_top hsum t htpos) g‖ₑ ^ 2 ≤
          ENNReal.ofReal D * ∏ i, eLpNorm (g i : rteRealVector n → ℂ) (p i) volume ^ 2) :
    ∀ x : ∀ _i,
      Auto.aux_integrableSimpleFuncSubmodule
        (volume : Measure (rteRealVector n)),
      ‖RawStability.aux_endpointLpCMLM p hp_top hsum t htpos
          (fun i ↦ Auto.aux_integrableSimpleFuncToLp
            (p i) volume (hp_top i) (x i))‖ₑ ^ 2 ≤
        ENNReal.ofReal D * ∏ i,
          ‖Auto.aux_integrableSimpleFuncToLp
            (p i) volume (hp_top i) (x i)‖ₑ ^ 2 := by
  intro x
  let g : Fin n → SimpleFunc (rteRealVector n) ℂ := fun i ↦ x i
  have hg (i : Fin n) : Integrable (g i : rteRealVector n → ℂ) volume := by
    exact memLp_one_iff_integrable.mp (x i).property
  have hmap :
      Auto.aux_extendLpCMLMToSimpleFuncIntegrable
        p volume hp_top (RawStability.aux_endpointLpCMLM p hp_top hsum t htpos) g =
      RawStability.aux_endpointLpCMLM p hp_top hsum t htpos
        (fun i ↦ Auto.aux_integrableSimpleFuncToLp
          (p i) volume (hp_top i) (x i)) := by
    rw [Auto.aux_extendLpCMLMToSimpleFuncIntegrable_apply_of_integrable
      p volume hp_top (RawStability.aux_endpointLpCMLM p hp_top hsum t htpos) g hg]
    rfl
  have hnorm (i : Fin n) :
      ‖Auto.aux_integrableSimpleFuncToLp
        (p i) volume (hp_top i) (x i)‖ₑ =
        eLpNorm (g i : rteRealVector n → ℂ) (p i) volume := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp
      ((SimpleFunc.memLp_iff_integrable
        (Auto.aux_simpleFuncExponent_ne_zero (p := p i))
        (hp_top i)).mpr (hg i)))
  calc
    ‖RawStability.aux_endpointLpCMLM p hp_top hsum t htpos
        (fun i ↦ Auto.aux_integrableSimpleFuncToLp
          (p i) volume (hp_top i) (x i))‖ₑ ^ 2 =
        ‖Auto.aux_extendLpCMLMToSimpleFuncIntegrable
          p volume hp_top (RawStability.aux_endpointLpCMLM p hp_top hsum t htpos) g‖ₑ ^ 2 := by
      rw [hmap]
    _ ≤ ENNReal.ofReal D * ∏ i,
        eLpNorm (g i : rteRealVector n → ℂ) (p i) volume ^ 2 := hsimple g hg
    _ = ENNReal.ofReal D * ∏ i,
        ‖Auto.aux_integrableSimpleFuncToLp
          (p i) volume (hp_top i) (x i)‖ₑ ^ 2 := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [hnorm i]
end Auto
