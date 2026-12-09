-- Prove2me | solution 1 for Noba2021.Bridges.independentMarkTimeAETransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:35.459936+00:00
-- url     : https://prove2.me/submissions/d8fd1759-fcad-488a-b518-d13b4f29e092

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (T J : Ξ → ℝ) (hT : AEMeasurable T R) (hJ : AEMeasurable J R)
    (hLaw : R.map (fun ω => (T ω,J ω))=ρ.prod μ)
    (p : Ω×ℝ → Prop) (h : ∀ᵐ w ∂P.prod ρ,p w) :
    ∀ᵐ w ∂P.prod R,p (w.1,T w.2) := by
  let W (ω : Ξ) := (T ω,J ω)
  have hW : AEMeasurable W R := hT.prodMk hJ
  let B (p : Ω×Ξ) := (p.1,T p.2)
  have hB : AEMeasurable B (P.prod R) :=
    measurable_fst.aemeasurable.prodMk (hT.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hTr : R.map T=ρ := by
    have e := AEMeasurable.map_map_of_aemeasurable
      (μ:=R) (f:=W) (g:=Prod.fst) measurable_fst.aemeasurable hW
    change (R.map W).map Prod.fst=R.map T at e
    rw [hLaw] at e
    change (ρ.prod μ).fst=R.map T at e
    rw [Measure.fst_prod] at e
    exact e.symm
  let T' := hT.mk T
  have hB' : B =ᵐ[P.prod R] (fun p : Ω×Ξ => (p.1,T' p.2)) :=
    (Measure.quasiMeasurePreserving_snd.ae_eq hT.ae_eq_mk).mono
      (fun p hp => congrArg (Prod.mk p.1) hp)
  have H := Measure.map_prod_map P R measurable_id hT.measurable_mk
  rw [Measure.map_id,← Measure.map_congr hT.ae_eq_mk,hTr] at H
  have hLawB : (P.prod R).map B=P.prod ρ := by
    rw [Measure.map_congr hB']
    exact H.symm
  exact ae_of_ae_map hB (hLawB.symm ▸ h)
