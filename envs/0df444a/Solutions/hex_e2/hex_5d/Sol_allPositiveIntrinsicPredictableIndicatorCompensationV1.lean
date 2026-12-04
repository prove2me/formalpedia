-- Prove2me | solution 1 for allPositiveIntrinsicPredictableIndicatorCompensationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:16:02.635967+00:00
-- url     : https://prove2.me/submissions/78bfaa27-4f23-4669-b225-6f09144b0bf5

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Theorems.hex_fc.hex_46.Thm_predictableCompensationFromMeasurableRandomMeasureRectanglesV1
import Theorems.hex_77.hex_9b.Thm_intrinsicJumpGraphCountAEMeasurableAllPathsV1
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Theorems.hex_52.hex_f2.Thm_intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
open MeasureTheory Set
set_option autoImplicit false

private theorem measurableOfAEMeasurableOnCompleteMeasureV1
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [μ.IsComplete] (f : A → B) (hf : AEMeasurable f μ) : Measurable f := by
  intro C hC
  let g := hf.mk f
  let N := {a | f a ≠ g a}
  have hN : μ N = 0 := ae_iff.mp hf.ae_eq_mk
  have hmN : MeasurableSet N := Measure.IsComplete.out' N hN
  have hmSmall (D : Set A) (hD : D ⊆ N) : MeasurableSet D :=
    Measure.IsComplete.out' D (measure_mono_null hD hN)
  have hSame : f ⁻¹' C = ((g ⁻¹' C) \ N) ∪ ((f ⁻¹' C) ∩ N) := by
    ext a
    by_cases ha : f a = g a <;> simp [N,ha]
  rw [hSame]
  exact ((hf.measurable_mk hC).diff hmN).union (hmSmall _ Set.inter_subset_right)

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X L : NNReal → Ω → ℝ) (ν : Measure ℝ) [SigmaFinite ν] (hν : ν {0} = 0)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hX : ∀ t, Measurable (X t)) (hL0 : Measurable (L 0))
    (hR : ∀ w t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun r => X r w) (𝓝[<] t) (𝓝 (L t w)))
    (hmR : ∀ w, Measurable (fun t => X t w)) (hmL : ∀ w, Measurable (fun t => L t w))
    (hMean : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      (∫⁻ w, pathJumpMeasure X L w S ∂P) = referenceIntensity ν S)
    (hRect : ∀ (u v : NNReal) (B : Set ℝ) (A : Set Ω),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ w, pathJumpMeasure X L w (Ioc (u : ℝ) (v : ℝ) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      referenceIntensity ν (Ioc (u : ℝ) (v : ℝ) ×ˢ B) * P A)
    (E : Set ((NNReal × Ω) × ℝ)) (hE : MeasurableSet[F.predictable.prod inferInstance] E) :
    let S (w : Ω) : Set (ℝ × ℝ) := {z | ((z.1.toNNReal,w),z.2) ∈ E}
    AEMeasurable (fun w => pathJumpMeasure X L w (S w)) P ∧
      (∫⁻ w, pathJumpMeasure X L w (S w) ∂P) =
        ∫⁻ w, ∫⁻ u : ℝ in Ioi 0, ν {z : ℝ | ((u.toNNReal,w),z) ∈ E} ∂volume ∂P := by
  classical
  let M (w : Ω) := pathJumpMeasure X L w
  let Q := referenceIntensity ν
  letI : SFinite Q := by unfold Q referenceIntensity; infer_instance
  let S (w : Ω) : Set (ℝ × ℝ) := {z | ((z.1.toNNReal,w),z.2) ∈ E}
  let J (n : ℕ) : Set (ℝ × ℝ) := (Icc (0 : ℝ) (n : ℝ)).prod univ
  let JP : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let JC : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ univ
  let D : Set (Ω × (ℝ × ℝ)) := {p | p.2 ∈ S p.1}
  have hfst : @Measurable ((NNReal × Ω) × ℝ) (NNReal × Ω)
      inferInstance F.predictable Prod.fst :=
    fun S hS => (F.predictable_le_prod S hS).preimage measurable_fst
  have hpair : @Measurable ((NNReal × Ω) × ℝ) ((NNReal × Ω) × ℝ)
      inferInstance (F.predictable.prod inferInstance) (fun z => (z.1, z.2)) :=
    hfst.prodMk measurable_snd
  have hE' : MeasurableSet E := by simpa using hpair hE
  have hD : MeasurableSet D := hE'.preimage
    (((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  have hS (w : Ω) : MeasurableSet (S w) := hD.preimage (measurable_const.prodMk measurable_id)
  constructor
  · exact intrinsicJumpGraphCountAEMeasurableAllPathsV1 P X L hX hL0 hR hL D hD
  have hJ (n : ℕ) : MeasurableSet (J n) := measurableSet_Icc.prod MeasurableSet.univ
  have hJP : MeasurableSet JP := measurableSet_Ioi.prod MeasurableSet.univ
  have hJC : MeasurableSet JC := measurableSet_Ici.prod MeasurableSet.univ
  let psi : ℝ → ℝ → Ω → ENNReal := fun t z w => E.indicator (fun _ => (1 : ENNReal)) ((t.toNNReal,w),z)
  have hpsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Ω) × ℝ => psi (z.1.1 : ℝ) z.2 z.1.2) := by
    simpa [psi] using
      (measurable_const.indicator hE : Measurable[F.predictable.prod inferInstance] (E.indicator (fun _ => (1 : ENNReal))))
  have hEval (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) : Measurable (fun w => M w T) :=
    measurableOfAEMeasurableOnCompleteMeasureV1 P _
      (intrinsicJumpCountAEMeasurableAllPathsV1 P X L hX hL0 hR hL T hT)
  have hBound := predictableCompensationFromMeasurableRandomMeasureRectanglesV1
    P ν F M hEval hMean hRect psi hpsi
  have eqLeft (m : Measure (ℝ × ℝ)) (w : Ω) (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) :
      (∫⁻ z in T, psi z.1 z.2 w ∂m) = m (S w ∩ T) := by
    change (∫⁻ z in T, (S w).indicator (fun _ => (1 : ENNReal)) z ∂m) = _
    calc
      _ = m.restrict T (S w) := lintegral_indicator_one (hS w)
      _ = _ := Measure.restrict_apply (hS w)
  have region (T : Set ℝ) (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
      Q.restrict (T ×ˢ univ) = ((volume : Measure ℝ).restrict T).prod ν := by
    rw [show Q = ((volume : Measure ℝ).restrict (Ici 0)).prod ν by rfl,
      ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hT,
      Set.inter_eq_left.mpr hT0]
  have eqRight (w : Ω) (T : Set ℝ) (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) :
      Q (S w ∩ (T ×ˢ univ)) = ∫⁻ t in T, ν {z : ℝ | ((t.toNNReal,w),z) ∈ E} ∂volume := by
    rw [← eqLeft Q w _ (hT.prod MeasurableSet.univ), region T hT hT0]
    have hM : Measurable (fun z : ℝ × ℝ => psi z.1 z.2 w) := measurable_const.indicator (hS w)
    rw [lintegral_prod _ hM.aemeasurable]
    apply lintegral_congr
    intro t
    let V : Set ℝ := {z : ℝ | ((t.toNNReal,w),z) ∈ E}
    have hV : MeasurableSet V := (hS w).preimage (measurable_const.prodMk measurable_id)
    exact lintegral_indicator_one hV
  have hJMon : Monotone J := by
    intro n m hnm p hp
    exact ⟨⟨hp.1.1,hp.1.2.trans (by exact_mod_cast hnm)⟩,hp.2⟩
  have hCov : (⋃ n, J n) = JC := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨hn.1.1, hn.2⟩
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt p.1
      exact ⟨n,⟨⟨h.1,hn.le⟩,h.2⟩⟩
  have hSupp (w : Ω) := intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
    X L w (hmR w) (hmL w) ν hν (S w) (hS w)
  have hMainSub (C : Set (ℝ × ℝ)) (hC : Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ) ⊆ C)
      (m : Measure (ℝ × ℝ)) (w : Ω)
      (h : m (S w ∩ (Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ))) = m (S w)) :
      m (S w ∩ C) = m (S w) :=
    le_antisymm (measure_mono inter_subset_left)
      (h ▸ measure_mono (Set.inter_subset_inter_right (S w) hC))
  have hpSub : Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ) ⊆ JP := fun _ h => ⟨h.1,trivial⟩
  have hcSub : Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ) ⊆ JC := fun _ h => ⟨Set.mem_Ici.mpr (Set.mem_Ioi.mp h.1).le,trivial⟩
  have hApproach (m : Measure (ℝ × ℝ)) (w : Ω) :
      m (S w ∩ JC) = ⨆ n, m (S w ∩ J n) := by
    rw [← hCov, Set.inter_iUnion]
    have hh : Directed (· ⊆ ·) (fun n => S w ∩ J n) :=
      (show Monotone (fun n => S w ∩ J n) from fun i j hij => Set.inter_subset_inter_right _ (hJMon hij)).directed_le
    simpa only [lintegral_one, Measure.restrict_apply_univ] using
      (setLIntegral_iUnion_of_directed (μ := m) (fun _ : ℝ × ℝ => (1 : ENNReal)) hh)
  have hMcount (n : ℕ) : AEMeasurable (fun w => M w (S w ∩ J n)) P := by
    have hDn : MeasurableSet (D ∩ Prod.snd ⁻¹' J n) := hD.inter ((hJ n).preimage measurable_snd)
    exact intrinsicJumpGraphCountAEMeasurableAllPathsV1 P X L hX hL0 hR hL _ hDn
  have hQcount (n : ℕ) : AEMeasurable (fun w => Q (S w ∩ J n)) P := by
    have hDn : MeasurableSet (D ∩ Prod.snd ⁻¹' J n) := hD.inter ((hJ n).preimage measurable_snd)
    exact (measurable_measure_prodMk_left hDn).aemeasurable
  have hMlim : (∫⁻ w, M w (S w) ∂P) = ⨆ n, ∫⁻ w, M w (S w ∩ J n) ∂P := by
    have he (w : Ω) : M w (S w) = ⨆ n, M w (S w ∩ J n) :=
      (hMainSub JC hcSub (M w) w (hSupp w).1).symm.trans (hApproach (M w) w)
    simp_rw [he]
    exact lintegral_iSup' hMcount (Filter.Eventually.of_forall (fun w i j hij =>
      measure_mono (Set.inter_subset_inter_right (S w) (hJMon hij))))
  have hQlim : (∫⁻ w, Q (S w) ∂P) = ⨆ n, ∫⁻ w, Q (S w ∩ J n) ∂P := by
    have he (w : Ω) : Q (S w) = ⨆ n, Q (S w ∩ J n) :=
      (hMainSub JC hcSub Q w (hSupp w).2).symm.trans (hApproach Q w)
    simp_rw [he]
    exact lintegral_iSup' hQcount (Filter.Eventually.of_forall (fun w i j hij =>
      measure_mono (Set.inter_subset_inter_right (S w) (hJMon hij))))
  have hFinite (n : ℕ) :
      (∫⁻ w, M w (S w ∩ J n) ∂P) = ∫⁻ w, Q (S w ∩ J n) ∂P := by
    calc
      _ = ∫⁻ w, ∫⁻ z in J n, psi z.1 z.2 w ∂M w ∂P :=
        lintegral_congr (fun w => (eqLeft (M w) w (J n) (hJ n)).symm)
      _ = ∫⁻ w, ∫⁻ t : ℝ in Icc (0 : ℝ) (n : ℝ), ∫⁻ z : ℝ, psi t z w ∂ν ∂volume ∂P := by
        simpa only [J, NNReal.coe_natCast] using hBound (n : NNReal)
      _ = _ := by
        apply lintegral_congr; intro w
        rw [show J n = Icc (0 : ℝ) (n : ℝ) ×ˢ univ by rfl,
          eqRight w _ measurableSet_Icc (fun _ h => h.1)]
        apply setLIntegral_congr_fun measurableSet_Icc
        intro t ht
        let V : Set ℝ := {z : ℝ | ((t.toNNReal,w),z) ∈ E}
        have hV : MeasurableSet V := (hS w).preimage (measurable_const.prodMk measurable_id)
        exact lintegral_indicator_one hV
  calc
    _ = ∫⁻ w, Q (S w) ∂P := by rw [hMlim,hQlim,iSup_congr hFinite]
    _ = _ := by
      apply lintegral_congr
      intro w
      rw [← hMainSub JP hpSub Q w ((hSupp w).2)]
      exact eqRight w _ measurableSet_Ioi (fun _ h => Set.mem_Ici.mpr (Set.mem_Ioi.mp h).le)
