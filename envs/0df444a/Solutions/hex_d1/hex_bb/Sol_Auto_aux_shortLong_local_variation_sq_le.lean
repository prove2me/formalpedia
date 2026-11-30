-- Prove2me | solution 1 for Auto.aux_shortLong_local_variation_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:24:43.572334+00:00
-- url     : https://prove2.me/submissions/6c2a90d4-45b1-4dc2-9f8f-104a384cff89

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_16.hex_61.Thm_Auto_aux_shortLong_pointwise_local_energy
public import Theorems.hex_b0.hex_69.Thm_Auto_aux_shortLong_joint_measurable_twistedAverageAtScale
public import Theorems.hex_37.hex_fa.Thm_Auto_aux_shortLong_lp_chain_energy_eq_lintegral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (J : ℕ) (k : ℤ) :
    (finiteVariationSeminorm
      (fun s : aux_dyadicInterval k ↦
        aux_shortLong_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (aux_tBump phi)
          (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
  let psi : SchwartzMap ℝ ℝ :=
    SchwartzMap.smulLeftCLM ℝ (fun u : ℝ ↦ u) phi
  let tau : SchwartzMap ℝ ℝ := SchwartzMap.derivCLM ℝ ℝ psi
  have htau : (tau : ℝ → ℝ) = aux_tBump phi := by
    funext u
    change SchwartzMap.derivCLM ℝ ℝ psi u = aux_tBump phi u
    simp only [SchwartzMap.derivCLM_apply, aux_tBump]
    congr 1
    funext z
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [smul_eq_mul]
  let R : ℝ≥0∞ := ∫⁻ t in Set.Icc (1 : ℝ) 2,
    eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun u ↦ tau u)
      (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  have hR : R = ∫⁻ t in Set.Icc (1 : ℝ) 2,
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (aux_tBump phi)
        (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
    dsimp [R]
    rw [htau]
  have hchain (u : {v : Fin (J + 1) → aux_dyadicInterval k // Monotone v}) :
      (∑ j : Fin J,
        ‖aux_shortLong_averageLp hn phi f (u.1 j.succ) -
          aux_shortLong_averageLp hn phi f (u.1 j.castSucc)‖ₑ ^ (2 : ℝ)) ≤ R := by
    let H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ≥0∞ := fun x t ↦
      ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
        (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
    have hpoint (x : EuclideanSpace ℝ (Fin n)) :
        (∑ j : Fin J,
          ‖twistedAverageAtScale (u.1 j.succ) (fun q ↦ phi q) (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (u.1 j.castSucc) (fun q ↦ phi q)
              (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ)) ≤
          ∫⁻ t in Set.Icc (1 : ℝ) 2, H x t := by
      have h := aux_shortLong_pointwise_local_energy phi f.1 x J k u.1 u.2
      rw [← htau] at h
      exact h
    have hpointInt :
        (∫⁻ x,
          ∑ j : Fin J,
            ‖twistedAverageAtScale (u.1 j.succ) (fun q ↦ phi q)
                (fun i y ↦ f.1 i y) x -
              twistedAverageAtScale (u.1 j.castSucc) (fun q ↦ phi q)
                (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ)) ≤
          ∫⁻ x, ∫⁻ t in Set.Icc (1 : ℝ) 2, H x t := by
      apply lintegral_mono
      exact hpoint
    have hjoint : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          twistedAverageAtScale ((2 : ℝ) ^ k * z.2) (fun q ↦ tau q)
            (fun i y ↦ f.1 i y) z.1)
        (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) := by
      exact (aux_shortLong_joint_measurable_twistedAverageAtScale tau f.1 ((2 : ℝ) ^ k)
        |>.comp_measurable measurable_swap).aestronglyMeasurable
    have hHmeas : AEMeasurable (Function.uncurry H)
        (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) := by
      have hweight : AEMeasurable
          (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ENNReal.ofReal z.2⁻¹)
          (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) :=
        ((measurable_inv.comp measurable_snd).ennreal_ofReal).aemeasurable
      change AEMeasurable
        ((fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ‖twistedAverageAtScale ((2 : ℝ) ^ k * z.2) (fun q ↦ tau q)
            (fun i y ↦ f.1 i y) z.1‖ₑ ^ (2 : ℝ)) *
          fun z ↦ ENNReal.ofReal z.2⁻¹) _
      exact (hjoint.enorm.pow_const _).mul hweight
    have hswap := lintegral_lintegral_swap hHmeas
    have htonelli :
        (∫⁻ x, ∫⁻ t in Set.Icc (1 : ℝ) 2, H x t) = R := by
      rw [hswap]
      change (∫⁻ t in Set.Icc (1 : ℝ) 2,
        ∫⁻ x, ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
          (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) = R
      dsimp [R]
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
      rw [lintegral_mul_const' (ENNReal.ofReal t⁻¹)
        (fun x ↦ ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
          (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ)) ENNReal.ofReal_ne_top]
      have hnorm : eLpNorm
          (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
            (fun i y ↦ f.1 i y) x) 2 volume ^ (2 : ℝ) =
          ∫⁻ x, ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
            (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) := by
        have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume)
          (f := fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
            (fun i y ↦ f.1 i y) x) (p := (2 : NNReal)) (by norm_num)
        simpa [ENNReal.rpow_two] using h
      rw [← hnorm]
    calc
      (∑ j : Fin J,
        ‖aux_shortLong_averageLp hn phi f (u.1 j.succ) -
          aux_shortLong_averageLp hn phi f (u.1 j.castSucc)‖ₑ ^ (2 : ℝ)) =
          ∫⁻ x,
            ∑ j : Fin J,
              ‖twistedAverageAtScale (u.1 j.succ) (fun q ↦ phi q)
                  (fun i y ↦ f.1 i y) x -
                twistedAverageAtScale (u.1 j.castSucc) (fun q ↦ phi q)
                  (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) :=
          aux_shortLong_lp_chain_energy_eq_lintegral hn phi f J k u.1 u.2
      _ ≤ ∫⁻ x, ∫⁻ t in Set.Icc (1 : ℝ) 2, H x t := hpointInt
      _ = R := htonelli
  have hroot : finiteVariationSeminorm
      (fun s : aux_dyadicInterval k ↦ aux_shortLong_averageLp hn phi f (s : ℝ)) 2 J ≤
      R ^ ((2 : ℝ)⁻¹) := by
    rw [finiteVariationSeminorm]
    apply iSup_le
    intro u
    have h := ENNReal.rpow_le_rpow (hchain u) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    simpa only [← enorm_eq_nnnorm] using h
  have hsquare := ENNReal.rpow_le_rpow hroot (by norm_num : (0 : ℝ) ≤ 2)
  have hright : (R ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) = R := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hright] at hsquare
  rw [← hR]
  exact hsquare
end Auto
