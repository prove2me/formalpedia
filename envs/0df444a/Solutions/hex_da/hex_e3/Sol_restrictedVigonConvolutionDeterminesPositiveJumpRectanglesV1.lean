-- Prove2me | solution 1 for restrictedVigonConvolutionDeterminesPositiveJumpRectanglesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:29:36.628089+00:00
-- url     : https://prove2.me/submissions/e754d63e-5779-4abe-a83a-29dc11682a38

import Mathlib
import Theorems.hex_2a.hex_77.Thm_vigonTailFromCommonRenewalOvershootKernelV1
open Set MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem descendingPotentialOriginalJumpShiftMeasureApplyV1
    (U : Measure (NNReal × ℝ)) (nu : Measure ℝ) [SigmaFinite nu]
    (At : Set NNReal) (Ah : Set ℝ) (ht : MeasurableSet At) (hh : MeasurableSet Ah) :
    let Q := U.restrict (Prod.snd ⁻¹' Ici (0:ℝ))
    let g (p : (NNReal × ℝ) × ℝ) : NNReal × ℝ := (p.1.1,p.2-p.1.2)
    ((Q.prod nu).map g) {p | p.1 ∈ At ∧ p.2 ∈ Ah} =
      ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
        nu {z : ℝ | z-p.2 ∈ Ah} ∂U := by
  let C : Set (NNReal × ℝ) := Prod.snd ⁻¹' Ici (0:ℝ)
  let Q := U.restrict C
  let g (p : (NNReal × ℝ) × ℝ) : NNReal × ℝ := (p.1.1,p.2-p.1.2)
  let B : Set (NNReal × ℝ) := {p | p.1 ∈ At ∧ p.2 ∈ Ah}
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.sub (measurable_snd.comp measurable_fst))
  have hB : MeasurableSet B := (ht.preimage measurable_fst).inter (hh.preimage measurable_snd)
  have hC : MeasurableSet C := measurableSet_Ici.preimage measurable_snd
  have hA : MeasurableSet (Prod.fst ⁻¹' At : Set (NNReal × ℝ)) := ht.preimage measurable_fst
  have hInter : (Prod.fst ⁻¹' At : Set (NNReal × ℝ)) ∩ C =
      {p | p.1 ∈ At ∧ 0 ≤ p.2} := rfl
  change ((Q.prod nu).map g) B = _
  rw [Measure.map_apply hg hB,Measure.prod_apply (hB.preimage hg), ← hInter,
    ← Measure.restrict_restrict hA,← lintegral_indicator hA]
  apply lintegral_congr
  intro p
  by_cases hp : p.1 ∈ At
  · have hE : Prod.mk p ⁻¹' (g ⁻¹' B) = {z : ℝ | z-p.2 ∈ Ah} := by
      ext z
      simp [g,B,hp]
    rw [hE,indicator_of_mem (show p ∈ Prod.fst ⁻¹' At from hp)]
  · have hE : Prod.mk p ⁻¹' (g ⁻¹' B) = (∅ : Set ℝ) := by
      ext z
      simp [g,B,hp]
    rw [hE,measure_empty,indicator_of_notMem (show p ∉ Prod.fst ⁻¹' At from hp)]

private theorem equalFiniteStrictPositiveTailsDeterminePositiveHeightSetsV1
    (mu nu : Measure ℝ)
    (hFin : ∀ d : ℝ, 0 < d → mu (Ioi d) < ⊤)
    (hEq : ∀ d : ℝ, 0 < d → mu (Ioi d) = nu (Ioi d)) :
    ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 → mu B = nu B := by
  intro B hm hB
  have hCut (d : ℝ) (hd : 0 < d) : mu.restrict (Ioi d) = nu.restrict (Ioi d) := by
    let M := mu.restrict (Ioi d)
    let N := nu.restrict (Ioi d)
    have hM : M univ = mu (Ioi d) := Measure.restrict_apply_univ (Ioi d)
    have hN : N univ = nu (Ioi d) := Measure.restrict_apply_univ (Ioi d)
    have hMN : M univ = N univ := by rw [hM,hN,hEq d hd]
    letI : IsFiniteMeasure M := ⟨hM ▸ hFin d hd⟩
    letI : IsFiniteMeasure N := ⟨hMN ▸ measure_lt_top M univ⟩
    have hR (a : ℝ) : M (Ioi a) = N (Ioi a) := by
      have hI : Ioi a ∩ Ioi d = Ioi (max a d) := by
        ext x
        simp [max_lt_iff]
      change mu.restrict (Ioi d) (Ioi a) = nu.restrict (Ioi d) (Ioi a)
      rw [Measure.restrict_apply measurableSet_Ioi,Measure.restrict_apply measurableSet_Ioi,hI]
      exact hEq _ (hd.trans_le (le_max_right _ _))
    apply Measure.ext_of_Iic M N
    intro a
    rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top M _),
      measure_compl measurableSet_Ioi (measure_ne_top N _),hMN,hR]
  let C (n : ℕ) := B ∩ Ioi (1/((n:ℝ)+1))
  have hCm (n:ℕ) : mu (C n) = nu (C n) := by
    have he := congrArg (fun f : Measure ℝ => f B) (hCut (1/((n:ℝ)+1)) (by positivity))
    rw [Measure.restrict_apply hm,Measure.restrict_apply hm] at he
    exact he
  have hmon : Monotone C := by
    intro n m hnm y hy
    have hn : (n:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hnm
    have hle : 1/((m:ℝ)+1) ≤ 1/((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) hn
    exact ⟨hy.1,hle.trans_lt hy.2⟩
  have hU : ⋃ n, C n = B := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨_,hn⟩
      exact hn.1
    · intro hy
      obtain ⟨n,hn⟩ := exists_nat_gt (1/y)
      refine ⟨n,hy,?_⟩
      change 1 / ((n:ℝ)+1) < y
      have hpos : 0 < y := hB hy
      have hn' : 1/y < (n:ℝ)+1 := hn.trans_le (by linarith)
      have he := (div_lt_iff₀ hpos).mp hn'
      exact (div_lt_iff₀ (show 0 < (n:ℝ)+1 by positivity)).2 (by simpa only [mul_comm] using he)
  rw [← hU,hmon.measure_iUnion,hmon.measure_iUnion]
  simp_rw [hCm]

/-- Mixed chronologic-age and height-jump rectangles are determined by the
common strict crossing renewal convolution. -/
theorem solution
    (U : Measure ℝ) (Uh nuAsc : Measure (NNReal × ℝ))
    (nu : Measure ℝ) [SigmaFinite nu]
    (At : Set NNReal) (ht : MeasurableSet At)
    (hMass : ∀ x > (0:ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤)
    (hFin : ∀ d > (0:ℝ), nuAsc {p | p.1 ∈ At ∧ d < p.2} < ⊤)
    (hCommon : ∀ x y : ℝ, 0 < x → 0 < y →
      (∫⁻ h in Icc 0 x, nuAsc {p | p.1 ∈ At ∧ y+x-h < p.2} ∂U) =
        ∫⁻ h in Icc 0 x, ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
          nu (Ioi (y+x-h+p.2)) ∂Uh ∂U) :
    ∀ Ah : Set ℝ, MeasurableSet Ah → Ah ⊆ Ioi 0 →
      nuAsc {p | p.1 ∈ At ∧ p.2 ∈ Ah} =
        ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
          nu {z : ℝ | z-p.2 ∈ Ah} ∂Uh := by
  let C : Set (NNReal × ℝ) := Prod.fst ⁻¹' At
  let D : Set (NNReal × ℝ) := {p | p.1 ∈ At ∧ 0 ≤ p.2}
  let h (p : (NNReal × ℝ) × ℝ) : NNReal × ℝ := (p.1.1,p.2-p.1.2)
  let M := (((Uh.restrict (Prod.snd ⁻¹' Ici (0:ℝ))).prod nu).map h)
  let A := (nuAsc.restrict C).map Prod.snd
  let B := (M.restrict C).map Prod.snd
  let Uhat := (Uh.restrict D).map Prod.snd
  have hC : MeasurableSet C := ht.preimage measurable_fst
  have hD : MeasurableSet D := hC.inter (measurableSet_Ici.preimage measurable_snd)
  have hA (H : Set ℝ) (hH : MeasurableSet H) :
      A H = nuAsc {p | p.1 ∈ At ∧ p.2 ∈ H} := by
    rw [show A = (nuAsc.restrict C).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hH, Measure.restrict_apply (hH.preimage measurable_snd)]
    congr 1
    ext p
    exact and_comm
  have hB (H : Set ℝ) (hH : MeasurableSet H) :
      B H = ∫⁻ p : NNReal × ℝ in D, nu {z : ℝ | z-p.2 ∈ H} ∂Uh := by
    rw [show B = (M.restrict C).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hH,Measure.restrict_apply (hH.preimage measurable_snd)]
    convert descendingPotentialOriginalJumpShiftMeasureApplyV1 Uh nu At H ht hH using 2
    ext p
    exact and_comm
  have hShift (t : ℝ) :
      (∫⁻ p : NNReal × ℝ in D, nu (Ioi (t+p.2)) ∂Uh) =
        ∫⁻ z : ℝ in Ici 0, nu (Ioi (t+z)) ∂Uhat := by
    have hF : Measurable (fun z : ℝ => nu (Ioi (t+z))) :=
      Antitone.measurable fun z w hzw => measure_mono (Ioi_subset_Ioi (by linarith))
    rw [← lintegral_indicator measurableSet_Ici,show Uhat = (Uh.restrict D).map Prod.snd from rfl,
      lintegral_map (hF.indicator measurableSet_Ici) measurable_snd]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := Uh) hD] with p hp
    exact (indicator_of_mem (show p.2 ∈ Ici (0:ℝ) from hp.2)
      (fun z : ℝ => nu (Ioi (t+z)))).symm
  have hCo (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      (∫⁻ h in Icc 0 x, A (Ioi (y+x-h)) ∂U) =
        ∫⁻ h in Icc 0 x, ∫⁻ z in Ici 0, nu (Ioi (y+x-h+z)) ∂Uhat ∂U := by
    calc
      _ = ∫⁻ h in Icc 0 x, nuAsc {p | p.1 ∈ At ∧ y+x-h < p.2} ∂U := by
        apply lintegral_congr
        intro h
        exact hA _ measurableSet_Ioi
      _ = ∫⁻ h in Icc 0 x, ∫⁻ p : NNReal × ℝ in D, nu (Ioi (y+x-h+p.2)) ∂Uh ∂U :=
        hCommon x y hx hy
      _ = _ := by
        apply lintegral_congr
        intro h
        exact hShift (y+x-h)
  have hs := vigonTailFromCommonRenewalOvershootKernelV1 U Uhat nu A hMass hCo
  have hEq (y : ℝ) (hy : 0 < y) : A (Ioi y) = B (Ioi y) := by
    rw [hs y hy,hB _ measurableSet_Ioi,← hShift]
    apply lintegral_congr
    intro p
    congr 1
    ext z
    change (y+p.2 < z) ↔ y < z-p.2
    constructor <;> intro h <;> linarith
  intro Ah hh hAh
  have he := equalFiniteStrictPositiveTailsDeterminePositiveHeightSetsV1 A B
    (fun d hd => (hA _ measurableSet_Ioi).trans_lt (hFin d hd)) hEq Ah hh hAh
  simpa only [hA Ah hh,hB Ah hh] using he
