-- Prove2me | solution 1 for Kyprianou.Ch06.real_levy_triplet_left_limits_on_independent_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:59:48.274314+00:00
-- url     : https://prove2.me/submissions/77afe879-015a-49e1-8c55-d7e8125ae72b

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06 Kyprianou.Ch05

/-- Lift a real Lévy process, its exact triplet, and its left-limit
version to a product with an independent probability coordinate.
This allows all exponential rates to use a single original process. -/
theorem solution
    {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X XL : ℝ≥0 → Ω → ℝ) (b : ℝ) (σ₂ : ℝ≥0) (ν : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b σ₂ ν)
    (hLeft : IsLeftLimitVersion P X XL) :
    let Y : ℝ≥0 → Ω × Z → ℝ := fun t z => X t z.1
    let YL : ℝ≥0 → Ω × Z → ℝ := fun t z => XL t z.1
    IsRealLevyProcess (P.prod Q) Y ∧ IsLevyKhintchineTriplet (P.prod Q) Y b σ₂ ν ∧
      IsLeftLimitVersion (P.prod Q) Y YL := by
  obtain ⟨hm,h0,hs,hi,hc⟩ := hX
  have hf : MeasurePreserving (Prod.fst : Ω × Z → Ω) (P.prod Q) P :=
    measurePreserving_fst
  have he {S : Set Ω} (hS : MeasurableSet S) : P.prod Q (Prod.fst ⁻¹' S) = P S := by
    rw [← Measure.map_apply measurable_fst hS, hf.map_eq]
  have hae {p : Ω → Prop} (h : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂(P.prod Q), p z.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rwa [hf.map_eq]
  have hmap {Y : Ω → ℝ} (hY : Measurable Y) :
      (P.prod Q).map (fun z : Ω × Z => Y z.1) = P.map Y := by
    change (P.prod Q).map (Y ∘ Prod.fst) = P.map Y
    rw [← Measure.map_map hY measurable_fst, hf.map_eq]
  refine ⟨⟨fun t => (hm t).comp measurable_fst, hae h0, ?_, ?_, hae hc⟩, ?_, hae hLeft⟩
  · intro s t
    have hinc : Measurable (fun w => X (s+t) w - X s w) := (hm (s+t)).sub (hm s)
    rw [hmap hinc, hmap (hm t)]
    exact hs s t
  · intro n times ht A hA
    have hE (i : Fin n) : MeasurableSet
        {w | X (times i.succ) w - X (times i.castSucc) w ∈ A i} :=
      ((hm (times i.succ)).sub (hm (times i.castSucc))) (hA i)
    have hAll : MeasurableSet
        {w | ∀ i : Fin n, X (times i.succ) w - X (times i.castSucc) w ∈ A i} := by
      have hh : {w | ∀ i : Fin n, X (times i.succ) w - X (times i.castSucc) w ∈ A i} =
          ⋂ i : Fin n, {w | X (times i.succ) w - X (times i.castSucc) w ∈ A i} := by
        ext w
        simp
      rw [hh]
      exact MeasurableSet.iInter hE
    change P.prod Q (Prod.fst ⁻¹' {w | ∀ i : Fin n,
        X (times i.succ) w - X (times i.castSucc) w ∈ A i}) = _
    rw [he hAll]
    rw [hi n times ht A hA]
    apply Finset.prod_congr rfl
    intro i hi'
    exact (he (hE i)).symm
  · refine ⟨hT.1, hT.2.1, hT.2.2.1, ?_⟩
    intro t θ
    have hφ : Measurable (fun w => Complex.exp (Complex.I * (↑(θ * X t w) : ℂ))) := by
      have := hm t
      fun_prop
    have hh : (∫ z, Complex.exp (Complex.I * (↑(θ * X t z.1) : ℂ)) ∂(P.prod Q)) =
        ∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P := by
      calc
        _ = ∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ))
            ∂(P.prod Q).map (Prod.fst : Ω × Z → Ω) :=
          (integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable).symm
        _ = _ := by rw [hf.map_eq]
    exact hh.trans (hT.2.2.2 t θ)
