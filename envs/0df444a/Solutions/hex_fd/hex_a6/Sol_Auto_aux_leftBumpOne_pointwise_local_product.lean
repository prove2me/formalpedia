-- Prove2me | solution 1 for Auto.aux_leftBumpOne_pointwise_local_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:20.754128+00:00
-- url     : https://prove2.me/submissions/773e610e-e6d3-4cad-9e16-9f560f9d214b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_a9.hex_87.Thm_Auto_aux_leftBumpOne_twistedAverageAtScale_contDiffOn
public import Theorems.hex_41.hex_67.Thm_Auto_aux_leftBumpOne_Aphi_lintegral
public import Theorems.hex_71.hex_bd.Thm_Auto_aux_twistedAverageAtScale_hasDerivAt
public import Theorems.hex_a9.hex_d5.Thm_Auto_ftcCsR


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (J : ℕ) (k : ℤ)
    (u : Fin (J + 1) → aux_dyadicInterval k) (hu : Monotone u) :
    (∑ j : Fin J,
      ‖twistedAverageAtScale (u j.succ) (fun q ↦ phi q) (fun i y ↦ f i y) x -
        twistedAverageAtScale (u j.castSucc) (fun q ↦ phi q) (fun i y ↦ f i y) x‖ₑ ^
          (2 : ℝ)) ≤
      8 *
        (∫⁻ t in Set.Icc (1 : ℝ) 2,
          ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ phi q)
            (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ^ ((2 : ℝ)⁻¹) *
        (∫⁻ t in Set.Icc (1 : ℝ) 2,
          ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (aux_tBump phi)
              (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ^
            ((2 : ℝ)⁻¹) := by
  let α : ℝ := (2 : ℝ) ^ k
  let β : ℝ := (2 : ℝ) ^ (k + 1)
  let a : ℝ → ℝ := fun t ↦
    twistedAverageAtScale t (fun q ↦ phi q) (fun i y ↦ f i y) x
  let psi : SchwartzMap ℝ ℝ :=
    SchwartzMap.smulLeftCLM ℝ (fun q : ℝ ↦ q) phi
  let tau : SchwartzMap ℝ ℝ := SchwartzMap.derivCLM ℝ ℝ psi
  have htau : (tau : ℝ → ℝ) = aux_tBump phi := by
    funext z
    change SchwartzMap.derivCLM ℝ ℝ psi z = aux_tBump phi z
    simp only [SchwartzMap.derivCLM_apply, aux_tBump]
    congr 1
    funext z
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [smul_eq_mul]
  have hα : 0 < α := by
    dsimp [α]
    exact zpow_pos (by norm_num) _
  have hβ : β = α * 2 := by
    dsimp [α, β]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hαβ : α < β := by rw [hβ]; nlinarith
  have hcont : ContDiffOn ℝ 1 a (Set.Icc α β) :=
    aux_leftBumpOne_twistedAverageAtScale_contDiffOn phi f x hα hαβ
  let U : {v : Fin (J + 1) → Set.Icc α β // Monotone v} :=
    ⟨fun j ↦ ⟨u j, by simpa only [α, β, aux_dyadicInterval] using (u j).2⟩,
      by
        intro i j hij
        exact hu hij⟩
  have hchain :
      (∑ j : Fin J,
        ‖a (U.1 j.succ) - a (U.1 j.castSucc)‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) ≤
        finiteVariationSeminorm (fun s : Set.Icc α β ↦ a s) 2 J := by
    rw [finiteVariationSeminorm]
    exact le_iSup (fun v : {v : Fin (J + 1) → Set.Icc α β // Monotone v} ↦
      (∑ j : Fin J,
        (‖a (v.1 j.succ) - a (v.1 j.castSucc)‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^
          ((2 : ℝ)⁻¹)) U
  have hsquare := ENNReal.rpow_le_rpow hchain (by norm_num : (0 : ℝ) ≤ 2)
  have hleft :
      ((∑ j : Fin J,
        ‖a (U.1 j.succ) - a (U.1 j.castSucc)‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)) ^
          (2 : ℝ) =
        ∑ j : Fin J,
          ‖a (U.1 j.succ) - a (U.1 j.castSucc)‖ₑ ^ (2 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hleft] at hsquare
  have hftc := (ftcCsR J hα hαβ a hcont).2
  have hrawSq : (aux_logarithmicL2 α β a) ^ (2 : ℝ) =
      ∫⁻ t, ‖a t‖ₑ ^ (2 : ℝ) ∂aux_logarithmicMeasure α β := by
    unfold aux_logarithmicL2
    simpa [ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (μ := aux_logarithmicMeasure α β)
        (f := a) (p := (2 : NNReal)) (by norm_num : (2 : NNReal) ≠ 0))
  have hrawIntegral :
      (∫⁻ t, ‖a t‖ₑ ^ (2 : ℝ) ∂aux_logarithmicMeasure α β) =
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ phi q)
          (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
    simpa only [α, β, a] using aux_leftBumpOne_Aphi_lintegral phi f x k
  have hderivSq :
      (aux_logarithmicL2 α β (fun t ↦ t * deriv a t)) ^ (2 : ℝ) =
      ∫⁻ t, ‖t * deriv a t‖ₑ ^ (2 : ℝ) ∂aux_logarithmicMeasure α β := by
    unfold aux_logarithmicL2
    simpa [ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (μ := aux_logarithmicMeasure α β)
        (f := fun t ↦ t * deriv a t) (p := (2 : NNReal))
        (by norm_num : (2 : NNReal) ≠ 0))
  have hderivEq (t : ℝ) (ht : t ∈ Set.Icc α β) :
      t * deriv a t = -twistedAverageAtScale t (aux_tBump phi)
        (fun i y ↦ f i y) x := by
    have h := aux_twistedAverageAtScale_hasDerivAt phi f x t
      (lt_of_lt_of_le hα ht.1)
    rw [h.deriv]
    field_simp [ne_of_gt (lt_of_lt_of_le hα ht.1)]
  have hmem : ∀ᵐ t ∂aux_logarithmicMeasure α β, t ∈ Set.Icc α β := by
    unfold aux_logarithmicMeasure
    exact (withDensity_absolutelyContinuous (volume.restrict (Set.Icc α β)) _).ae_le
      (self_mem_ae_restrict measurableSet_Icc)
  have hderivLog :
      (∫⁻ t, ‖t * deriv a t‖ₑ ^ (2 : ℝ) ∂aux_logarithmicMeasure α β) =
      ∫⁻ t, ‖twistedAverageAtScale t (fun q ↦ tau q) (fun i y ↦ f i y) x‖ₑ ^
        (2 : ℝ) ∂aux_logarithmicMeasure α β := by
    apply lintegral_congr_ae
    filter_upwards [hmem] with t ht
    rw [hderivEq t ht, ← htau]
    simp
  have htauIntegral :
      (∫⁻ t, ‖twistedAverageAtScale t (fun q ↦ tau q) (fun i y ↦ f i y) x‖ₑ ^
          (2 : ℝ) ∂aux_logarithmicMeasure α β) =
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (aux_tBump phi)
          (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
    rw [← htau]
    simpa only [α, β] using aux_leftBumpOne_Aphi_lintegral tau f x k
  have hrawRoot : aux_logarithmicL2 α β a =
      (∫⁻ t in Set.Icc (1 : ℝ) 2,
        ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ phi q)
          (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ^ ((2 : ℝ)⁻¹) := by
    calc
      aux_logarithmicL2 α β a = (aux_logarithmicL2 α β a ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
        rw [← ENNReal.rpow_mul]
        norm_num
      _ = _ := by rw [hrawSq, hrawIntegral]
  have hderivRoot : aux_logarithmicL2 α β (fun t ↦ t * deriv a t) =
      (∫⁻ t in Set.Icc (1 : ℝ) 2,
        ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (aux_tBump phi)
          (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ^ ((2 : ℝ)⁻¹) := by
    calc
      aux_logarithmicL2 α β (fun t ↦ t * deriv a t) =
          (aux_logarithmicL2 α β (fun t ↦ t * deriv a t) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
        rw [← ENNReal.rpow_mul]
        norm_num
      _ = _ := by rw [hderivSq, hderivLog, htauIntegral]
  calc
    (∑ j : Fin J,
      ‖twistedAverageAtScale (u j.succ) (fun q ↦ phi q) (fun i y ↦ f i y) x -
        twistedAverageAtScale (u j.castSucc) (fun q ↦ phi q) (fun i y ↦ f i y) x‖ₑ ^
          (2 : ℝ)) =
        ∑ j : Fin J,
          ‖a (U.1 j.succ) - a (U.1 j.castSucc)‖ₑ ^ (2 : ℝ) := by
      congr 2 with j
    _ ≤ (finiteVariationSeminorm (fun s : Set.Icc α β ↦ a s) 2 J) ^ (2 : ℝ) := hsquare
    _ ≤ 8 * aux_logarithmicL2 α β a *
        aux_logarithmicL2 α β (fun t ↦ t * deriv a t) := hftc
    _ = _ := by rw [hrawRoot, hderivRoot]
end Auto
