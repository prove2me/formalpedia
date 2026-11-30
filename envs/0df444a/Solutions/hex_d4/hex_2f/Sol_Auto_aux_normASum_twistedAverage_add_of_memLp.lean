-- Prove2me | solution 1 for Auto.aux_normASum_twistedAverage_add_of_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:26.264386+00:00
-- url     : https://prove2.me/submissions/1d4f918f-1e2e-4a14-be24-395e6ca770c4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_7a.hex_dd.Thm_Auto_aux_normASum_E1_to_real_measurePreserving
public import Theorems.hex_95.hex_66.Thm_Auto_aux_normASum_twistedAverage_eq_E1Kernel
public import Theorems.hex_01.hex_83.Thm_Auto_MemW0_aux_memW0_slice
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ)
    (hK0 : MemW0 K)
    (u v : ℝ → ℝ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hK : ∀ x s, K (x, s) = ∏ i,
      f i (x + (s 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) :
    twistedAverage (u + v) (fun i x ↦ f i x) =
      twistedAverage u (fun i x ↦ f i x) + twistedAverage v (fun i x ↦ f i x) := by
  funext x
  simp only [Pi.add_apply]
  rw [aux_normASum_twistedAverage_eq_E1Kernel (u + v) f x,
    aux_normASum_twistedAverage_eq_E1Kernel u f x,
    aux_normASum_twistedAverage_eq_E1Kernel v f x]
  let E1 := EuclideanSpace ℝ (Fin 1)
  let u1 : E1 → ℝ := fun s => u (s 0)
  let v1 : E1 → ℝ := fun s => v (s 0)
  have hu1 : MemLp u1 2 volume := by
    have h := hu.comp_measurePreserving aux_normASum_E1_to_real_measurePreserving
    simpa [u1, Function.comp_def] using h
  have hv1 : MemLp v1 2 volume := by
    have h := hv.comp_measurePreserving aux_normASum_E1_to_real_measurePreserving
    simpa [v1, Function.comp_def] using h
  have hKslice : MemLp (fun s : E1 => K (x, s)) 2 volume :=
    (hK0.aux_memW0_slice x).memLp (by norm_num)
  have huInt : Integrable (fun s : E1 => u1 s * K (x, s)) :=
    hu1.integrable_mul hKslice
  have hvInt : Integrable (fun s : E1 => v1 s * K (x, s)) :=
    hv1.integrable_mul hKslice
  have hleft : (∫ s : E1, (u + v) (s 0) *
      ∏ i, f i (x + (s 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) =
      ∫ s : E1, (u1 s + v1 s) * K (x, s) := by
    apply integral_congr_ae
    filter_upwards [] with s
    rw [hK]
    dsimp [u1, v1]
  rw [hleft]
  calc
    (∫ s : E1, (u1 s + v1 s) * K (x, s)) =
        ∫ s : E1, (u1 s * K (x, s) + v1 s * K (x, s)) := by
          apply integral_congr_ae
          filter_upwards [] with s
          ring
    _ = (∫ s : E1, u1 s * K (x, s)) + ∫ s : E1, v1 s * K (x, s) :=
      integral_add huInt hvInt
    _ = _ := by
      congr 1
      · apply integral_congr_ae
        filter_upwards [] with s
        rw [hK]
      · apply integral_congr_ae
        filter_upwards [] with s
        rw [hK]
end Auto
