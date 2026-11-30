-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.setIntegral_fderiv_apply_eq_zero_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:54.606892+00:00
-- url     : https://prove2.me/submissions/5fb8233d-426a-484e-a378-3fce694b3590

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_TorsionForm_FlatAcyc_setIntegral_add_right_of_periodic
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution :
    ∀ {g : ℕ} (M : Submodule ℤ (Fl g)) (D : Set (Fl g)), MeasurableSet D → Bornology.IsBounded D →
      IsAddFundamentalDomain M.toAddSubgroup D volume → ∀ (F : Fl g → ℂ), ContDiff ℝ 1 F →
      (∀ l ∈ M, ∀ x, F (x + l) = F x) → ∀ y : Fl g, ∫ x in D, fderiv ℝ F x y = 0 := by
  intro g M D hDm hDb hD F hF hper y
  by_cases hc : Countable M.toAddSubgroup
  swap
  · have h0 : volume D = 0 := by
      by_contra hne
      have := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := volume)
        (As := fun l : M.toAddSubgroup => l +ᵥ D) (fun l => hD.nullMeasurableSet_vadd l) hD.aedisjoint
      apply hc
      have hu : {l : M.toAddSubgroup | 0 < volume (l +ᵥ D)} = Set.univ := by
        ext l
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, measure_vadd]
        exact pos_iff_ne_zero.mpr hne
      rw [hu] at this
      exact Set.countable_univ_iff.mp this
    exact setIntegral_measure_zero _ h0
  set f : Fl g → ℂ := fun x => fderiv ℝ F x y with hfdef
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hfc : Continuous f := (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfper : ∀ l ∈ M, ∀ x, f (x + l) = f x := by
    intro l hl x
    have e : (fun z => F (z + l)) = F := funext fun z => hper l hl z
    simp only [hfdef]
    rw [← fderiv_comp_add_right, e]
  have hint : ∀ h : Fl g → ℂ, Continuous h → IntegrableOn h D volume := fun h hh =>
    (hh.continuousOn.integrableOn_compact hDb.isCompact_closure).mono_set subset_closure

  have hftc : ∀ x, F (x + y) - F x = ∫ s in (0:ℝ)..1, f (x + s • y) := by
    intro x
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => F (x + s • y)) (f (x + s • y)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => x + s • y) y s := by
        simpa using ((hasDerivAt_id s).smul_const y).const_add x
      exact (hdiff (x + s • y)).hasFDerivAt.comp_hasDerivAt s h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((hfc.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)]
    simp

  have hcont2 : Continuous (Function.uncurry fun (x : Fl g) (s : ℝ) => f (x + s • y)) :=
    hfc.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hint2 : Integrable (Function.uncurry fun (x : Fl g) (s : ℝ) => f (x + s • y))
      ((volume.restrict D).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    refine (hcont2.continuousOn.integrableOn_compact
      (hDb.isCompact_closure.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set ?_
    exact Set.prod_mono subset_closure Set.Ioc_subset_Icc_self
  have hFc : Continuous F := hF.continuous
  have key : ∫ x in D, (F (x + y) - F x) = ∫ x in D, f x := by
    calc ∫ x in D, (F (x + y) - F x) = ∫ x in D, ∫ s in Set.Ioc (0:ℝ) 1, f (x + s • y) := by
          refine setIntegral_congr_fun hDm (fun x _ => ?_)
          rw [hftc x, intervalIntegral.integral_of_le zero_le_one]
      _ = ∫ s in Set.Ioc (0:ℝ) 1, ∫ x in D, f (x + s • y) := integral_integral_swap hint2
      _ = ∫ s in Set.Ioc (0:ℝ) 1, ∫ x in D, f x := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
          exact setIntegral_add_right_of_periodic M hD f hfper (s • y)
      _ = ∫ x in D, f x := by simp
  have hzero : ∫ x in D, (F (x + y) - F x) = 0 := by
    rw [integral_sub (hint (fun x => F (x + y)) (hFc.comp (continuous_id.add continuous_const))) (hint _ hFc),
      setIntegral_add_right_of_periodic M hD F hper y, sub_self]
  rw [← key, hzero]
end GlobalTheory.TorsionForm.FlatAcyc
