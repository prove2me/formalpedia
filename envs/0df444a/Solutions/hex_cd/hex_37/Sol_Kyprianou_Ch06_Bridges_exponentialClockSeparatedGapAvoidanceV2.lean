-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.exponentialClockSeparatedGapAvoidanceV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:43:00.710134+00:00
-- url     : https://prove2.me/submissions/b62e3079-d409-4289-a573-f7ba4be6883e

import Mathlib
import Theorems.hex_fd.hex_8f.Thm_AvramDividend_Classical_exp_clock_residual_density_lintegral_shift_ws01d
import Theorems.hex_19.hex_17.Thm_Kyprianou_Ch06_Bridges_separatedLevyPathClockProductLawV2
import Theorems.hex_6a.hex_87.Thm_Kyprianou_Ch06_Bridges_fixedLevelAlmostEveryTimeAvoidIndependentLevelV2
import Theorems.hex_c2.hex_aa.Thm_Kyprianou_Ch06_expClockResidualRewardFactorisation
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The law of the independent gap increment avoids the past-minus-future level
for almost every gap length, after the exponential clock survives the gap. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (Y : Real → Omega → Real)
    (hY : Measurable (fun z : Real × Omega => Y z.1 z.2))
    (hYX : ∀ r : Real, Y r =ᵐ[P] X r.toNNReal)
    (hAtom : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | Y r w = x} = 0)
    (a : NNReal)
    (H : (NNReal → Real) → Real) (hH : Measurable H)
    (hRaw : Measurable[PerfCorrMSQ.natFiltr X a] (fun w => H (fun u => X u w)))
    (G : (NNReal → Real) × Real → Real) (hG : Measurable G)
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      let b := a+r.toNNReal
      P {w | b ≤ e w ∧
        X b w-X a w = H (fun u => X u w) -
          G ((fun u => X (b+u) w-X b w),(e w : Real)-(b : Real))} = 0 := by
  let path (w : Omega) (u : NNReal) := X u w
  have hm : Measurable path := measurable_pi_iff.mpr hX.1
  let mu := P.map (H ∘ path)
  let k := (P.map path).prod (expMeasure p)
  letI : IsProbabilityMeasure (expMeasure p) := isProbabilityMeasure_expMeasure hp
  letI : IsProbabilityMeasure (P.map path) := Measure.isProbabilityMeasure_map hm.aemeasurable
  letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hH.comp hm).aemeasurable
  let L (z : Real × ((NNReal → Real) × Real)) := z.1-G z.2
  have hL : Measurable L := measurable_fst.sub (hG.comp measurable_snd)
  let nu := (mu.prod k).map L
  letI : IsProbabilityMeasure nu := Measure.isProbabilityMeasure_map hL.aemeasurable
  have ha := Bridges.fixedLevelAlmostEveryTimeAvoidIndependentLevelV2 P Y hY nu hAtom
  filter_upwards [ha, ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : Real)))] with r hr hrpos
  let b := a+r.toNNReal
  let lam := P.map (X r.toNNReal)
  letI : IsProbabilityMeasure lam := Measure.isProbabilityMeasure_map (hX.1 _).aemeasurable
  have hnull : (lam.prod nu) {z : Real × Real | z.1 = z.2} = 0 := by
    have hy : Measurable (Y r) := hY.comp (measurable_const.prodMk measurable_id)
    have hh := Measure.map_prod_map P nu hy (measurable_id : Measurable (id : Real → Real))
    rw [Measure.map_id] at hh
    dsimp only [lam]
    rw [← Measure.map_congr (hYX r),hh,Measure.map_apply (hy.prodMap measurable_id)
      (measurableSet_eq_fun measurable_fst measurable_snd)]
    exact hr
  let T := (((mu.prod lam).prod (P.map path)).prod (expMeasure p))
  let E : Set (((Real × Real) × (NNReal → Real)) × Real) :=
    {z | (b : Real) ≤ z.2 ∧ z.1.1.2 = z.1.1.1-G (z.1.2,z.2-(b : Real))}
  have hE : MeasurableSet E := by
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_eq_fun (measurable_snd.comp (measurable_fst.comp measurable_fst))
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
          (hG.comp ((measurable_snd.comp measurable_fst).prodMk
            (measurable_snd.sub measurable_const)))))
  have hLaw := Bridges.separatedLevyPathClockProductLawV2 P X hX a b
    (show a ≤ b by dsimp [b]; exact le_self_add) H hH hRaw e he p hp hExp hind
  dsimp only at hLaw
  have hba : b-a = r.toNNReal := by simp [b]
  rw [hba] at hLaw
  have hmap : Measurable (fun w => (((H (path w), X b w-X a w),
      fun u => X (b+u) w-X b w),(e w : Real))) :=
    (((hH.comp hm).prodMk ((hX.1 b).sub (hX.1 a))).prodMk
      (measurable_pi_iff.mpr fun u => (hX.1 _).sub (hX.1 _))).prodMk he.coe_nnreal_real
  have heq := congrArg (fun m : Measure (((Real × Real) × (NNReal → Real)) × Real) => m E) hLaw
  rw [Measure.map_apply hmap hE] at heq
  change P _ = T E at heq
  have hpre : {w | b ≤ e w ∧ X b w-X a w = H (path w) -
      G ((fun u => X (b+u) w-X b w),(e w : Real)-(b : Real))} =
      (fun w => (((H (path w), X b w-X a w),
      fun u => X (b+u) w-X b w),(e w : Real))) ⁻¹' E := by
    ext w
    simp [E,NNReal.coe_le_coe]
  change P {w | b ≤ e w ∧ X b w-X a w = H (path w) -
      G ((fun u => X (b+u) w-X b w),(e w : Real)-(b : Real))} = 0
  rw [hpre,heq]
  -- Apply memorylessness to each past/gap pair, then Tonelli to the residual level.
  let J : (Real × Real) × ((NNReal → Real) × Real) → ENNReal :=
    fun z => if z.1.2 = z.1.1-G z.2 then 1 else 0
  have hJ : Measurable J := Measurable.ite
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      ((measurable_fst.comp measurable_fst).sub (hG.comp measurable_snd)))
    measurable_const measurable_const
  have hshift (uv : Real × Real) :
      (∫⁻ z : (NNReal → Real) × Real,
        if (b : Real) ≤ z.2 then J (uv,(z.1,z.2-(b : Real))) else 0 ∂k) =
      ENNReal.ofReal (Real.exp (-p*(b : Real))) * ∫⁻ z, J (uv,z) ∂k := by
    rw [lintegral_prod _ (by exact (Measurable.ite
      (measurableSet_le measurable_const measurable_snd)
      (hJ.comp (measurable_const.prodMk (measurable_fst.prodMk
        (measurable_snd.sub measurable_const)))) measurable_const).aemeasurable)]
    have hj : Measurable (fun z : (NNReal → Real) × Real => J (uv,z)) := hJ.comp (measurable_const.prodMk measurable_id)
    rw [show k = (P.map path).prod (expMeasure p) from rfl,lintegral_prod _ hj.aemeasurable]
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_congr
    intro f
    let R : Real → ENNReal := fun t => J (uv,(f,t))
    have hR : Measurable R := hJ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    change (∫⁻ t, (if (b : Real) ≤ t then R (t-(b : Real)) else 0) ∂expMeasure p) =
      ENNReal.ofReal (Real.exp (-p*(b : Real))) * ∫⁻ t, R t ∂expMeasure p
    have hpdf : Measurable (exponentialPDF p) := (measurable_exponentialPDFReal p).ennreal_ofReal
    change (∫⁻ t, _ ∂volume.withDensity (exponentialPDF p)) = _ * ∫⁻ t, _ ∂volume.withDensity (exponentialPDF p)
    have hRm : Measurable (fun t : Real => if (b : Real) ≤ t then R (t-(b : Real)) else 0) := Measurable.ite (measurableSet_le measurable_const measurable_id) (hR.comp (measurable_id.sub measurable_const)) measurable_const
    rw [lintegral_withDensity_eq_lintegral_mul _ hpdf hRm,
      lintegral_withDensity_eq_lintegral_mul _ hpdf hR]
    simp only [Pi.mul_apply, mul_ite, mul_zero]
    simpa only [neg_mul] using AvramDividend.Classical.exp_clock_residual_density_lintegral_shift_ws01d p hp b R hR
  have hJ0 : (∫⁻ z, J z ∂((mu.prod lam).prod k)) = 0 := by
    let M : ((Real × Real) × ((NNReal → Real) × Real)) → Real × Real :=
      fun z => (z.1.2,L (z.1.1,z.2))
    have hM : Measurable M := (measurable_snd.comp measurable_fst).prodMk
      (hL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hMlaw : Measure.map M ((mu.prod lam).prod k) = lam.prod nu := by
      let A : (Real × Real) × ((NNReal → Real) × Real) ≃ᵐ
          Real × (Real × ((NNReal → Real) × Real)) :=
        MeasurableEquiv.prodAssoc
      let B : (Real × Real) × ((NNReal → Real) × Real) →
          (Real × Real) × ((NNReal → Real) × Real) :=
        fun z => (z.1.swap,z.2)
      have hB : Measurable B := (measurable_swap.comp measurable_fst).prodMk measurable_snd
      have hBL : Measure.map B ((mu.prod lam).prod k) = (lam.prod mu).prod k := by
        change Measure.map (Prod.map Prod.swap id) ((mu.prod lam).prod k) = _
        rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id]
      let C : Real × (Real × ((NNReal → Real) × Real)) → Real × Real := Prod.map id L
      have hC : Measurable C := measurable_id.prodMap hL
      have hEq : M = C ∘ (A ∘ B) := rfl
      rw [hEq,← Measure.map_map hC (A.measurable.comp hB),← Measure.map_map A.measurable hB,hBL]
      have hA : Measure.map A ((lam.prod mu).prod k) = lam.prod (mu.prod k) :=
        Measure.prodAssoc_prod
      rw [hA]
      change Measure.map (Prod.map id L) (lam.prod (mu.prod k)) = _
      rw [← Measure.map_prod_map _ _ measurable_id hL,Measure.map_id]
    let I : Real × Real → ENNReal := {z | z.1 = z.2}.indicator 1
    have hI : Measurable I := measurable_const.indicator
      (measurableSet_eq_fun measurable_fst measurable_snd)
    have hj : J = fun z => I (M z) := rfl
    rw [hj,← lintegral_map hI hM,hMlaw]
    exact (lintegral_indicator_one (measurableSet_eq_fun measurable_fst measurable_snd)).trans hnull
  rw [← lintegral_indicator_one hE]
  let A : (((Real × Real) × (NNReal → Real)) × Real) ≃ᵐ
    (Real × Real) × ((NNReal → Real) × Real) := MeasurableEquiv.prodAssoc
  have hA : Measure.map A T = (mu.prod lam).prod k := Measure.prodAssoc_prod
  let Q : (Real × Real) × ((NNReal → Real) × Real) → ENNReal :=
    fun z => if (b : Real) ≤ z.2.2 then J (z.1,(z.2.1,z.2.2-(b : Real))) else 0
  have hQ : Measurable Q := Measurable.ite
    (measurableSet_le measurable_const (measurable_snd.comp measurable_snd))
    (hJ.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).sub measurable_const)))) measurable_const
  have hQE : E.indicator (1 : (((Real × Real) × (NNReal → Real)) × Real) → ENNReal) = fun z => Q (A z) := by
    funext z
    unfold E Set.indicator Q J A
    simp only [mem_setOf_eq,Pi.one_apply,MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,Equiv.prodAssoc_apply]
    change (if ((b : Real) ≤ z.2 ∧ z.1.1.2 = z.1.1.1-G (z.1.2,z.2-(b : Real))) then 1 else 0) =
      if (b : Real) ≤ z.2 then
        (if z.1.1.2 = z.1.1.1-G (z.1.2,z.2-(b : Real)) then 1 else 0) else 0
    split_ifs <;> simp_all
  rw [hQE,← lintegral_map hQ A.measurable,hA,lintegral_prod _ hQ.aemeasurable]
  change (∫⁻ uv, ∫⁻ z : (NNReal → Real) × Real,
    if (b : Real) ≤ z.2 then J (uv,(z.1,z.2-(b : Real))) else 0 ∂k ∂(mu.prod lam)) = 0
  simp_rw [hshift]
  rw [lintegral_const_mul' _ _ (by simp),← lintegral_prod _ hJ.aemeasurable,hJ0,mul_zero]
