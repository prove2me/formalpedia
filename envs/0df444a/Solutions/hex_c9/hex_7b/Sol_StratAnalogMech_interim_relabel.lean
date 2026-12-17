-- Prove2me | solution 1 for StratAnalogMech.interim_relabel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:44:59.663348+00:00
-- url     : https://prove2.me/submissions/05221202-5573-4eb2-9128-b2063281eece

import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations

open MeasureTheory ProbabilityTheory StratAnalogMech
variable {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
  {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}
  {X X' : Mechanism E}

private lemma measurableJoint (σ : Strategy X) (i : I) :
    Measurable (fun s : Others T i => Measure.pi (fun j : {j // j ≠ i} => σ.σ j (s j))) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨v,hv,rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun j _ =>
    ((σ.σ j).measurable_coe (hv j (Set.mem_univ j))).comp (measurable_pi_apply j)

theorem solution (α : ∀ i, X.A i ≃ᵐ X'.A i) (τ : ∀ i, T i ≃ᵐ T i)
    (F : Prior T) (σ : Strategy X) (i : I) (t : T i) :
    othersLaw X' (relabelStrategy α τ σ) F i t =
      (othersLaw X σ (F.push τ) i (τ i t)).map
        (fun a (j : {j // j ≠ i}) => α j.val (a j)) := by
  let f (a : Others X.A i) (j : {j // j ≠ i}) := α j.val (a j)
  let g (s : Others T i) (j : {j // j ≠ i}) := τ j.val (s j)
  have hf : Measurable f := measurable_pi_lambda _ fun j => (α j.val).measurable.comp (measurable_pi_apply j)
  have hg : Measurable g := measurable_pi_lambda _ fun j => (τ j.val).measurable.comp (measurable_pi_apply j)
  have push : (F.push τ).cond i (τ i t) = (F.cond i t).map g := by
    change ((F.cond i).comap _ _).mapOfMeasurable g hg _ = _
    rw [Kernel.mapOfMeasurable_eq_map, Kernel.map_apply _ hg, Kernel.comap_apply, MeasurableEquiv.symm_apply_apply]
  unfold othersLaw
  rw [push]
  ext1 v hv
  rw [Measure.map_apply hf hv, Measure.bind_apply (hf hv) (measurableJoint σ i).aemeasurable,
      Measure.bind_apply hv (measurableJoint _ i).aemeasurable,
      lintegral_map (f := fun s => Measure.pi (fun j : {j // j ≠ i} => σ.σ j (s j)) (f ⁻¹' v)) ((Measure.measurable_coe (hf hv)).comp (measurableJoint σ i)) hg]
  apply lintegral_congr
  intro s
  change Measure.pi _ v = Measure.pi _ (f ⁻¹' v)
  rw [← Measure.map_apply hf hv]
  unfold f
  rw [Measure.pi_map_pi (fun j => (α j.val).measurable.aemeasurable)]
  rfl
