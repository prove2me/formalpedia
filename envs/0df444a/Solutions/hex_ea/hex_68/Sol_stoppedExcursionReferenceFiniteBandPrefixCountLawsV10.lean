-- Prove2me | solution 1 for stoppedExcursionReferenceFiniteBandPrefixCountLawsV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:48:55.161826+00:00
-- url     : https://prove2.me/submissions/ab2baf7d-294c-4aec-99c6-b40da03e852e

import Theorems.hex_e7.hex_43.Thm_poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
import Theorems.hex_f8.hex_d7.Thm_simpleMarkedPrefixCountLawsAgreeFromGridOccupanciesV10
import Theorems.hex_73.hex_c3.Thm_stoppedExcursionAndReferencePoissonAgreeOnFiniteGridOccupanciesV9
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem localTimeLebesgueMassOfShiftedWindowV9 (s d : NNReal) :
    (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))) (Ioc s (s+d)) = (d : ENNReal) := by
  have hh : Real.toNNReal ⁻¹' Ioc s (s+d) ∩ Ici (0 : ℝ) = Ioc (s : ℝ) ((s:ℝ)+d) := by
    ext x
    change (s < x.toNNReal ∧ x.toNNReal ≤ s+d) ∧ 0 ≤ x ↔
      (s : ℝ) < x ∧ x ≤ (s:ℝ)+d
    rw [Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe,NNReal.coe_add]
    exact ⟨fun h => h.1,fun h => ⟨h, (NNReal.coe_nonneg s).trans h.1.le⟩⟩
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioc,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc),hh,Real.volume_Ioc]
  rw [add_sub_cancel_left,ENNReal.ofReal_coe_nnreal]

open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite J]
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (ν : Measure ExcursionMarkV2) [SigmaFinite ν]
    (config' : Ω' → Measure (NNReal × ExcursionMarkV2))
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P'
        ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) config')
    (H : NNReal) (t : J → NNReal) (ht : ∀ j, t j ≤ H)
    (B : J → Set ExcursionMarkV2) (hB : ∀ j, MeasurableSet (B j))
    (δ : NNReal) (hδ : 0 < δ)
    (hBd : ∀ j b, b ∈ B j → (δ : WithTop NNReal) ≤ excursionLifetimeV2 b)
    (hRep : ∀ᵐ w ∂P', ∃ A : Set (NNReal × ExcursionMarkV2), Set.InjOn Prod.fst A ∧
      config' w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    (∀ (U : Set ExcursionMarkV2), MeasurableSet U →
      (∀ b ∈ U, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) →
      ν U ≠ ⊤ ∧ ∀ s : NNReal, Q s {w | config w {a : E | a.1 ≤ s ∧ a.2 ∈ U} = 0} =
        ENNReal.ofReal (Real.exp (-(ν U).toReal*(s:ℝ)))) →
    Measure.map (fun w j => config w (Ioc 0 (t j) ×ˢ B j)) (Q H) =
      Measure.map (fun w j => config' w (Ioc 0 (t j) ×ˢ B j)) P' := by
  classical
  dsimp only
  intro hV
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  have halive : MeasurableSet (alive H) := measurableSet_lt measurable_const hLife
  letI : IsProbabilityMeasure (Q H) := by
    constructor
    change (((P (alive H))⁻¹ • P.restrict (alive H)) : Measure Ω) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel
        ((hSurv H).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (measure_ne_top _ _)]
  have hGood : ∀ᵐ w ∂Q H, ∀ j, ∃ A : Set E, Set.InjOn Prod.fst A ∧
      (A ∩ (Ioc 0 H ×ˢ B j)).Finite ∧ config w = Measure.sum (fun a : A => Measure.dirac a.val) := by
    have hh : ∀ᵐ w ∂P.restrict (alive H), ∀ j, ∃ A : Set E, Set.InjOn Prod.fst A ∧
        (A ∩ (Ioc 0 H ×ˢ B j)).Finite ∧ config w = Measure.sum (fun a : A => Measure.dirac a.val) := by
      apply (ae_restrict_iff' halive).mpr
      filter_upwards [hPoints] with w ⟨A,_,_,hd,hc,hf⟩ hw j
      refine ⟨A,hd,(hf H δ hw hδ).subset ?_,hc⟩
      rintro a ⟨ha,ht',hb⟩
      exact ⟨ha,ht'.2,hBd j _ hb⟩
    apply ae_iff.mpr
    rw [show Q H = (P (alive H))⁻¹ • P.restrict (alive H) from rfl,
      Measure.smul_apply,smul_eq_mul,ae_iff.mp hh,mul_zero]
  let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))
  have hMass : τ (Ioc 0 H) = (H : ENNReal) := by
    simpa only [zero_add] using localTimeLebesgueMassOfShiftedWindowV9 0 H
  have hRep' (j : J) : ∀ᵐ w ∂P', ∃ A : Set E, Set.InjOn Prod.fst A ∧
      (A ∩ (Ioc 0 H ×ˢ B j)).Finite ∧ config' w = Measure.sum (fun a : A => Measure.dirac a.val) := by
    have hfin : (τ.prod ν) (Ioc 0 H ×ˢ B j) ≠ ⊤ := by
      rw [Measure.prod_prod,hMass]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hV (B j) (hB j) (hBd j)).1
    have hh := poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10 P' (τ.prod ν) config' hPRM _
      (measurableSet_Ioc.prod (hB j)) hfin
    filter_upwards [hRep,hh] with w ⟨A,hI,hA⟩ hf
    exact ⟨A,hI,hf A hA,hA⟩
  apply simpleMarkedPrefixCountLawsAgreeFromGridOccupanciesV10 (Q H) P' config config' hConfig
    (Measure.measurable_of_measurable_coe _ hPRM.1.1) H t ht B hB hGood
    (Filter.eventually_all.mpr hRep')
  intro n
  let d := H / ((n:NNReal)+1)
  let D : Set ExcursionMarkV2 := {b | (δ : WithTop NNReal) ≤ excursionLifetimeV2 b}
  have he : ((n+1 : Nat) : NNReal)*d = H := by
    rw [Nat.cast_add,Nat.cast_one,mul_comm]
    exact div_mul_cancel₀ H (by positivity)
  have h := stoppedExcursionAndReferencePoissonAgreeOnFiniteGridOccupanciesV9 P P' life term config
    hLife hConfig q hSurv hReg ν config' hPRM d (n+1) B hB D hBd
    (fun U hU hDU => ⟨(hV U hU hDU).1,(hV U hU hDU).2 d⟩)
  simpa only [he] using h
