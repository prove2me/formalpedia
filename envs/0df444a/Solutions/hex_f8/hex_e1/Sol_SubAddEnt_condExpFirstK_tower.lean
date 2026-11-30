-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_tower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:29.704678+00:00
-- url     : https://prove2.me/submissions/b4cdc793-7018-470b-b085-765c13b95ff8

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_31.hex_4f.Thm_SubAddEnt_map_select_coords_prod_pi
import Theorems.hex_b8.hex_3f.Thm_SubAddEnt_condExpFirstK_tower_of_integrable_slice
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (k : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (_hf_nn : 0 ≤ᵐ[μˢ] f) (hf_int : Integrable f μˢ) :
    (fun x => condExpFirstK (μs := μs) k.castSucc f x) =ᵐ[μˢ]
    (fun x => condExpExceptCoord (μs := μs) k (condExpFirstK (μs := μs) k.succ f) x) := by

  -- The substitution map φ : μˢ × μˢ → μˢ that selects coords based on k
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def

  -- φ is measurable
  have hφ_meas : Measurable φ := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j.val < k.val
    · simp only [hφ_def, if_pos h]; exact measurable_fst.eval
    · simp only [hφ_def, if_neg h]; exact measurable_snd.eval

  -- Key: φ is measure-preserving from μˢ.prod μˢ to μˢ
  have hφ_mp : MeasurePreserving φ (μˢ.prod μˢ) μˢ := ⟨hφ_meas, map_select_coords_prod_pi k.castSucc⟩

  -- f ∘ φ is integrable on μˢ.prod μˢ because f is integrable on μˢ
  have hcomp_int : Integrable (f ∘ φ) (μˢ.prod μˢ) :=
    hφ_mp.integrable_comp_of_integrable hf_int

  -- By Fubini, for a.e. x, the slice y ↦ f(φ(x,y)) = f(x_{<k}, y) is integrable
  have hslice_int_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (φ (x, y))) μˢ :=
    hcomp_int.prod_right_ae

  -- For those x where the slice is integrable, apply the pointwise theorem
  filter_upwards [hslice_int_ae] with x hslice_x

  -- Verify the slice function matches what we need
  have hslice_eq : (fun y => f (fun j => if j.val < k.val then x j else y j)) =
                   (fun y => f (φ (x, y))) := by
    ext y
    simp only [hφ_def]

  -- Apply the pointwise theorem
  have hslice' : Integrable (fun y => f (fun j => if j.val < k.val then x j else y j)) μˢ := by
    rw [hslice_eq]
    exact hslice_x

  exact condExpFirstK_tower_of_integrable_slice k f x hf_meas hslice'
end SubAddEnt
