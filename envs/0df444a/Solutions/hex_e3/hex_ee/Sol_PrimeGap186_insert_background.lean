-- Prove2me | solution 1 for PrimeGap186.insert_background
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:26:27.067657+00:00
-- url     : https://prove2.me/submissions/41c3919c-fe76-4867-8108-154485c3e376

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_d1.hex_d1.Thm_PrimeGap186_finite_poisson_mark_insertion
open MeasureTheory
open scoped ENNReal
namespace PrimeGap186.Transfer
abbrev A := FiniteMeasure ℝ
lemma liftMeas {Ω : Type} [MeasurableSpace Ω] (f : Ω → A)
    (hf : Measurable (fun x => (f x : Measure ℝ))) : Measurable f :=
  hf.subtype_mk (p := fun m => IsFiniteMeasure m) (h := fun x => (f x).property)
noncomputable def mark (u : ℝ) : A := weightedEmpirical 1 (fun _ => u)
lemma ma : Measurable mark := by
  apply liftMeas
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have e (u : ℝ) : (mark u : Measure ℝ) s = ENNReal.ofReal u * Measure.dirac u s := by
    let atom : FiniteMeasure ℝ := ⟨Measure.dirac u, inferInstance⟩
    let w : FiniteMeasure ℝ := u.toNNReal • atom
    change ((↑(∑ _i : Fin 1, w)) : Measure ℝ) s = _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_nsmul]
    rfl
  simp_rw [e]
  exact measurable_id.ennreal_ofReal.mul ((Measure.measurable_coe hs).comp Measure.measurable_dirac)
lemma add {Ω : Type} [MeasurableSpace Ω] {f g : Ω → A}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x + g x) := by
  apply liftMeas
  exact (measurable_subtype_coe.comp hf).add (measurable_subtype_coe.comp hg)
end PrimeGap186.Transfer
open PrimeGap186 PrimeGap186.Transfer
theorem solution (P B : Measure (FiniteMeasure ℝ)) (μ : FiniteMeasure ℝ)
    (S : Set ℝ) (hs : MeasurableSet S)
    (hb : ∀ᵐ (b : FiniteMeasure ℝ) ∂B, (b : Measure ℝ) S = 0)
    (hp : ∀ g : FiniteMeasure ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ a, g a ∂P) = ∫⁻ b, ∫⁻ c, g (c + b) ∂finitePoissonLaw μ ∂B)
    (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a : FiniteMeasure ℝ, (a : Measure ℝ) S * f a ∂P) =
    ∫⁻ a, ∫⁻ u, let b := weightedEmpirical 1 (fun _ => u);
                  (b : Measure ℝ) S * f (b + a) ∂(μ : Measure ℝ) ∂P := by
  let G := fun a : A => ∫⁻ u, (mark u : Measure ℝ) S * f (mark u + a) ∂(μ : Measure ℝ)
  have hg : Measurable G := by
    have H : Measurable (fun p : A × ℝ =>
        (mark p.2 : Measure ℝ) S * f (mark p.2 + p.1)) :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (ma.comp measurable_snd))).mul
        (hf.comp (Transfer.add (ma.comp measurable_snd) measurable_fst))
    exact H.lintegral_prod_right'
  change _ = ∫⁻ a, G a ∂P
  rw [hp (fun a : A => (a : Measure ℝ) S * f a) (((Measure.measurable_coe hs).comp measurable_subtype_coe).mul hf), hp G hg]
  apply lintegral_congr_ae
  filter_upwards [hb] with b h
  have hcb (c : A) : ((c+b : A) : Measure ℝ) S = (c : Measure ℝ) S := by
    rw [FiniteMeasure.toMeasure_add, Measure.add_apply,h,add_zero]
  simp_rw [hcb]
  have e := finite_poisson_mark_insertion μ S hs (fun a => f (a + b))
    (hf.comp (Transfer.add measurable_id measurable_const))
  simp only [add_assoc] at e
  exact e