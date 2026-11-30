-- Prove2me | solution 1 for SeveralComplexVariables.hasDerivAt_cauchyTransform_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:04.583041+00:00
-- url     : https://prove2.me/submissions/eeac7cfc-94fe-4278-ba7f-00e823192052

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_e4.hex_30.Thm_SeveralComplexVariables_hasDerivAt_cauchyKernel_update
public import Theorems.hex_19.hex_9f.Thm_SeveralComplexVariables_cauchyKernel_ne_zero_on_torusWithRadii
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_b8.hex_64.Thm_SeveralComplexVariables_continuous_torusMapWithRadii
public import Theorems.hex_8f.hex_02.Thm_SeveralComplexVariables_isOpen_polydiscWithRadii
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_de.hex_bc.Thm_SeveralComplexVariables_torusMap_mem_closedPolydiscWithRadii
public import Theorems.hex_3f.hex_97.Thm_hasDerivAt_integral_of_continuousOn_compact
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


attribute [local simp] SeveralComplexVariables.count_multiIndexList

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
omit [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E}
    {c w : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hw : w ∈ polydiscWithRadii c R) (m : Fin d → ℕ) (i : Fin d) :
    HasDerivAt (fun a => cauchyTransform f c R m (update w i a))
      ((m i + 1 : ℂ) • cauchyTransform f c R (update m i (m i + 1)) w) (w i) := by
  let V : Set ℂ := (update w i) ⁻¹' polydiscWithRadii c R
  let K : Set (Fin d → ℝ) := Icc 0 (fun _ => 2 * π)
  let J (θ : Fin d → ℝ) : ℂ := ∏ j, R j * exp (θ j * I) * I
  let G (a : ℂ) (θ : Fin d → ℝ) :=
    J θ • cauchyKernel m (update w i a) (torusMap c R θ) • f (torusMap c R θ)
  let G' (a : ℂ) (θ : Fin d → ℝ) :=
    (m i + 1 : ℂ) • J θ • cauchyKernel (update m i (m i + 1))
      (update w i a) (torusMap c R θ) • f (torusMap c R θ)
  have hV : IsOpen V := (isOpen_polydiscWithRadii c R).preimage
    (continuous_const.update i continuous_id)
  have hwi : w i ∈ V := by simpa [V] using hw
  have hu : Continuous (fun p : ℂ × (Fin d → ℝ) => update w i p.1) :=
    (show Continuous (fun _ : ℂ × (Fin d → ℝ) => w) from continuous_const).update i continuous_fst
  have hker (k : Fin d → ℕ) : ContinuousOn
      (fun p : ℂ × (Fin d → ℝ) => cauchyKernel k (update w i p.1) (torusMap c R p.2))
      (V ×ˢ K) := by
    apply continuousOn_finsetProd
    intro j hj
    apply ContinuousOn.pow
    apply ContinuousOn.inv₀
    · exact ((((continuous_apply j).comp (continuous_torusMapWithRadii c R)).comp continuous_snd).sub
        ((continuous_apply j).comp hu)).continuousOn
    · intro p hp
      exact sub_ne_zero.mpr (cauchyKernel_ne_zero_on_torusWithRadii hR
        (by simpa [dist_eq_norm] using mem_polydiscWithRadii.mp hp.1 j))
  have hfun : ContinuousOn (fun p : ℂ × (Fin d → ℝ) => f (torusMap c R p.2)) (V ×ˢ K) :=
    hfc.comp ((continuous_torusMapWithRadii c R).comp continuous_snd).continuousOn
      (fun p _ => torusMap_mem_closedPolydiscWithRadii (fun j => (hR j).le) p.2)
  have hJ : Continuous (fun p : ℂ × (Fin d → ℝ) => J p.2) := by dsimp [J]; fun_prop
  have hG : ContinuousOn (fun p : ℂ × (Fin d → ℝ) => G p.1 p.2) (V ×ˢ K) :=
    hJ.continuousOn.smul ((hker m).smul hfun)
  have hG' : ContinuousOn (fun p : ℂ × (Fin d → ℝ) => G' p.1 p.2) (V ×ˢ K) :=
    continuousOn_const.smul (hJ.continuousOn.smul ((hker _).smul hfun))
  have hd : ∀ a ∈ V, ∀ θ ∈ K, HasDerivAt (fun b => G b θ) (G' a θ) a := by
    intro a ha θ hθ
    have hp : torusMap c R θ i - a ≠ 0 := by
      have H := sub_ne_zero.mpr (cauchyKernel_ne_zero_on_torusWithRadii
        (c := c) (θ := θ) (i := i) (w := update w i a) hR
        (by simpa [dist_eq_norm] using mem_polydiscWithRadii.mp ha i))
      simpa using H
    simpa only [G, G', Pi.smul_def, smul_smul, mul_assoc, mul_left_comm] using!
      ((hasDerivAt_cauchyKernel_update m w (torusMap c R θ) i a hp).smul_const
        (f (torusMap c R θ))).const_smul (J θ)
  have H := (hasDerivAt_integral_of_continuousOn_compact (μ := volume)
    (show IsCompact K from isCompact_Icc) hV hwi hG hG' hd).const_smul
      (((2 * π * I : ℂ) ^ d)⁻¹)
  have hval : (∫ θ in K, G' (w i) θ) = (m i + 1 : ℂ) •
      torusIntegral (fun z => cauchyKernel (update m i (m i + 1)) w z • f z) c R := by
    simp only [G', update_eq_self]
    rw [integral_smul]
    rfl
  rw [hval, smul_comm (((2 * π * I : ℂ) ^ d)⁻¹) (m i + 1 : ℂ)] at H
  simpa only [cauchyTransform, torusIntegral, G, K, J, Pi.smul_def] using! H
end SeveralComplexVariables
