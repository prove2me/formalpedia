-- Prove2me | solution 1 for FoundationsRL.StatLearning.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:32:00.157606+00:00
-- url     : https://prove2.me/submissions/cd58b98d-1c0c-4b21-8551-87730019722d

import Mathlib
import Definitions.hex_63.hex_c8.Def_FoundationsRL_StatLearning_excessLoss
import Definitions.hex_e1.hex_a1.Def_FoundationsRL_StatLearning_sqLoss
import Definitions.hex_b4.hex_20.Def_FoundationsRL_StatLearning_IsRegressionFunction
open MeasureTheory

namespace FoundationsRL.StatLearning.Lemma1Aux

lemma lift_aesm_comap {X : Type*} [mX : MeasurableSpace X] (M : Measure (X × ℝ)) {g : X → ℝ}
    (hg : AEStronglyMeasurable g M.fst) :
    AEStronglyMeasurable[MeasurableSpace.comap Prod.fst mX] (fun z : X × ℝ => g z.1) M := by
  obtain ⟨g', hg'm, hgg'⟩ := hg
  refine ⟨fun z => g' z.1, hg'm.comp_measurable (comap_measurable Prod.fst), ?_⟩
  exact ae_of_ae_map measurable_fst.aemeasurable hgg'

lemma key {X : Type*} [mX : MeasurableSpace X] (M : Measure (X × ℝ)) [IsProbabilityMeasure M]
    (hy : MemLp (fun z : X × ℝ => z.2) 2 M) (fstar : X → ℝ) (hfs : MemLp fstar 2 M.fst)
    (hreg : IsRegressionFunction M fstar) (g : X → ℝ) (hg : MemLp g 2 M.fst) :
    popLoss M sqLoss g - popLoss M sqLoss fstar = ∫ x, (g x - fstar x) ^ 2 ∂M.fst := by
  have Lg : MemLp (fun z : X × ℝ => g z.1) 2 M := hg.comp_of_map measurable_fst.aemeasurable
  have Lf : MemLp (fun z : X × ℝ => fstar z.1) 2 M := hfs.comp_of_map measurable_fst.aemeasurable
  have Lh : MemLp (fun z : X × ℝ => g z.1 - fstar z.1) 2 M := Lg.sub Lf
  have I1 : Integrable (fun z : X × ℝ => (g z.1 - z.2) ^ 2) M := (Lg.sub hy).integrable_sq
  have I2 : Integrable (fun z : X × ℝ => (fstar z.1 - z.2) ^ 2) M := (Lf.sub hy).integrable_sq
  have Idd : Integrable (fun z : X × ℝ => (g z.1 - fstar z.1) ^ 2) M := Lh.integrable_sq
  have Idy : Integrable (fun z : X × ℝ => (g z.1 - fstar z.1) * z.2) M := Lh.integrable_mul hy
  have Idf : Integrable (fun z : X × ℝ => (g z.1 - fstar z.1) * fstar z.1) M :=
    Lh.integrable_mul Lf
  have horth : ∫ z, (g z.1 - fstar z.1) * z.2 ∂M = ∫ z, (g z.1 - fstar z.1) * fstar z.1 ∂M := by
    have hm : MeasurableSpace.comap Prod.fst mX ≤ (inferInstance : MeasurableSpace (X × ℝ)) :=
      measurable_fst.comap_le
    have hhm := lift_aesm_comap M (g := fun x => g x - fstar x) (hg.1.sub hfs.1)
    have h1 := condExp_mul_of_aestronglyMeasurable_left hhm Idy hreg.1
    calc ∫ z, (g z.1 - fstar z.1) * z.2 ∂M
        = ∫ z, (M[(fun z : X × ℝ => g z.1 - fstar z.1) * (fun z : X × ℝ => z.2) |
            MeasurableSpace.comap Prod.fst mX]) z ∂M :=
          (integral_condExp hm).symm
      _ = _ := integral_congr_ae (by
          filter_upwards [h1, hreg.2] with z hz1 hz2
          rw [hz1, Pi.mul_apply, ← hz2])
  have hA : AEStronglyMeasurable (fun x => (g x - fstar x) ^ 2) M.fst :=
    (hg.1.sub hfs.1).pow 2
  rw [show ∫ x, (g x - fstar x) ^ 2 ∂M.fst = ∫ z, (g z.1 - fstar z.1) ^ 2 ∂M from
    integral_map measurable_fst.aemeasurable hA]
  unfold popLoss sqLoss
  rw [← integral_sub I1 I2]
  have e : ∀ z : X × ℝ, (g z.1 - z.2) ^ 2 - (fstar z.1 - z.2) ^ 2 =
      (g z.1 - fstar z.1) ^ 2 + 2 * ((g z.1 - fstar z.1) * fstar z.1 - (g z.1 - fstar z.1) * z.2) := by
    intro z; ring
  simp_rw [e]
  have J2 : Integrable
      (fun z : X × ℝ => 2 * ((g z.1 - fstar z.1) * fstar z.1 - (g z.1 - fstar z.1) * z.2)) M :=
    (Idf.sub Idy).const_mul 2
  rw [integral_add Idd J2, integral_const_mul, integral_sub Idf Idy, horth]
  ring

end FoundationsRL.StatLearning.Lemma1Aux

open FoundationsRL.StatLearning FoundationsRL.StatLearning.Lemma1Aux in
theorem solution {X : Type*} [MeasurableSpace X] (M : Measure (X × ℝ)) [IsProbabilityMeasure M]
    (F : Finset (X → ℝ)) (hF : F.Nonempty)
    (hy : MemLp (fun z : X × ℝ => z.2) 2 M) (hFL2 : ∀ g ∈ F, MemLp g 2 M.fst)
    (fstar : X → ℝ) (hfstar : fstar ∈ F) (hreg : IsRegressionFunction M fstar)
    (f : X → ℝ) (hf : MemLp f 2 M.fst) :
    excessLoss M sqLoss F hF f = ∫ x, (f x - fstar x) ^ 2 ∂M.fst := by
  have hfsL := hFL2 fstar hfstar
  have hinf : F.inf' hF (popLoss M sqLoss) = popLoss M sqLoss fstar := by
    refine le_antisymm (Finset.inf'_le _ hfstar) (Finset.le_inf' _ _ fun g hg => ?_)
    have h1 := key M hy fstar hfsL hreg g (hFL2 g hg)
    have h2 : 0 ≤ ∫ x, (g x - fstar x) ^ 2 ∂M.fst := integral_nonneg fun x => sq_nonneg _
    linarith
  unfold excessLoss
  rw [hinf]
  exact key M hy fstar hfsL hreg f hf
