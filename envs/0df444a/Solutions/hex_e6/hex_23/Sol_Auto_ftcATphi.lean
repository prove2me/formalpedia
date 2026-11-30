-- Prove2me | solution 1 for Auto.ftcATphi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:07.613347+00:00
-- url     : https://prove2.me/submissions/01ce5ec5-f939-47b6-9b5d-0297591c4e99

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_8a.hex_83.Thm_Auto_twistedAverageAtScale_hasDerivAt
public import Theorems.hex_71.hex_7f.Thm_Auto_logarithmic_setIntegral_rescale

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℤ) :
    (∫ t : ℝ in Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
      |t * deriv (fun s ↦
        twistedAverageAtScale s (fun u ↦ phi u) (fun i y ↦ f i y) x) t| ^ 2 * t⁻¹) =
      ∫ t : ℝ in Set.Icc 1 2,
        |twistedAverageAtScale ((2 : ℝ) ^ k * t) (aux_tBump phi)
          (fun i y ↦ f i y) x| ^ 2 * t⁻¹ := by
  let a : ℝ := (2 : ℝ) ^ k
  have ha : 0 < a := by
    dsimp [a]
    exact zpow_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ (k + 1) = a * 2 := by
    dsimp [a]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  let g : ℝ → ℝ := fun t ↦
    twistedAverageAtScale t (aux_tBump phi) (fun i y ↦ f i y) x
  have hderiv : ∀ t ∈ Set.Icc a (a * 2),
      t * deriv (fun s ↦
        twistedAverageAtScale s (fun u ↦ phi u) (fun i y ↦ f i y) x) t = -g t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h := twistedAverageAtScale_hasDerivAt phi f x t htpos
    rw [h.deriv]
    dsimp [g]
    field_simp [htpos.ne']
  rw [hpow]
  calc
    (∫ t : ℝ in Set.Icc a (a * 2),
        |t * deriv (fun s ↦ twistedAverageAtScale s (fun u ↦ phi u)
          (fun i y ↦ f i y) x) t| ^ 2 * t⁻¹) =
        ∫ t : ℝ in Set.Icc a (a * 2), |g t| ^ 2 * t⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change |t * deriv (fun s ↦ twistedAverageAtScale s (fun u ↦ phi u)
        (fun i y ↦ f i y) x) t| ^ 2 * t⁻¹ = |g t| ^ 2 * t⁻¹
      rw [hderiv t ht, abs_neg]
    _ = ∫ t : ℝ in Set.Icc 1 2, |g (a * t)| ^ 2 * t⁻¹ :=
      logarithmic_setIntegral_rescale a ha g
    _ = ∫ t : ℝ in Set.Icc 1 2,
        |twistedAverageAtScale ((2 : ℝ) ^ k * t) (aux_tBump phi)
          (fun i y ↦ f i y) x| ^ 2 * t⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      rfl
end Auto
