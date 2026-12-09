-- Prove2me | solution 1 for Noba2021.Bridges.diffuseMarkAvoidsExitClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:41:58.703163+00:00
-- url     : https://prove2.me/submissions/db6c4b71-ecad-4b7d-b73a-b3ec0b5a0807

import Theorems.hex_bb.hex_16.Thm_Noba2021_Bridges_independentDiffuseAvoidsCountablePathSet
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] [IsProbabilityMeasure μ]
    (T J : Ξ → ℝ) (hT : AEMeasurable T R) (hJ : AEMeasurable J R)
    (hLaw : R.map (fun ω => (T ω,J ω))=ρ.prod μ)
    (C : Ω → ℝ) (hC : Measurable C) :
    ∀ᵐ p ∂P.prod R,T p.2≠C p.1 := by
  let W (ω : Ξ) := (T ω,J ω)
  have hW : AEMeasurable W R := hT.prodMk hJ
  let B (p : Ω×Ξ) := (p.1,T p.2)
  have hB : AEMeasurable B (P.prod R) :=
    measurable_fst.aemeasurable.prodMk (hT.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hTr : R.map T=ρ := by
    -- First projection of the independent first-arrival and mark-size law.
    have he := AEMeasurable.map_map_of_aemeasurable
      (μ:=R) (f:=W) (g:=Prod.fst) measurable_fst.aemeasurable hW
    change (R.map W).map Prod.fst=R.map T at he
    rw [hLaw] at he
    change (ρ.prod μ).fst=R.map T at he
    rw [Measure.fst_prod] at he
    exact he.symm
  let T' := hT.mk T
  have hB' : B =ᵐ[P.prod R] (fun p : Ω×Ξ => (p.1,T' p.2)) :=
    (Measure.quasiMeasurePreserving_snd.ae_eq hT.ae_eq_mk).mono
      (fun p hp => congrArg (Prod.mk p.1) hp)
  have H := Measure.map_prod_map P R measurable_id hT.measurable_mk
  rw [Measure.map_id,← Measure.map_congr hT.ae_eq_mk,hTr] at H
  have hLawB : (P.prod R).map B=P.prod ρ := by
    rw [Measure.map_congr hB']
    exact H.symm
  let S : Set (Ω×ℝ) := {p | p.2=C p.1}
  have hSm : MeasurableSet S := measurableSet_eq_fun measurable_snd (hC.comp measurable_fst)
  have hN := Noba2021.Bridges.independentDiffuseAvoidsCountablePathSet P ρ S hSm
    (Eventually.of_forall fun ω => show ({C ω}:Set ℝ).Countable from countable_singleton _)
  have hZero : (P.prod R) (B ⁻¹' S)=0 := by
    rw [← Measure.map_apply_of_aemeasurable hB hSm,hLawB]
    exact hN
  apply ae_iff.mpr
  simpa only [B,S,Set.preimage_setOf_eq,not_ne_iff] using hZero
