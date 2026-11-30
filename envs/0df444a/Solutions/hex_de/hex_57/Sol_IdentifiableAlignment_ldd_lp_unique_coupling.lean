-- Prove2me | solution 1 for IdentifiableAlignment.ldd_lp_unique_coupling
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:16:06.269528+00:00
-- url     : https://prove2.me/submissions/a113256d-87b5-46f5-b52c-bc80e29c5302

import Mathlib
import Definitions.hex_29.hex_34.Def_IdentifiableAlignment_Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Bundle
open scoped ENNReal ContDiff Manifold

namespace IdentifiableAlignment

theorem _root_.solution {d : ℕ} [NeZero d] {M Za Zb : Type*}
    [MetricSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [MetricSpace Za] [ChartedSpace (EuclideanHalfSpace d) Za] [IsManifold (𝓡∂ d) ∞ Za]
    [RiemannianBundle (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Za] [MeasurableSpace Za] [BorelSpace Za]
    [MetricSpace Zb] [ChartedSpace (EuclideanHalfSpace d) Zb] [IsManifold (𝓡∂ d) ∞ Zb]
    [RiemannianBundle (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Zb] [MeasurableSpace Zb] [BorelSpace Zb]
    (P : Measure M) [IsProbabilityMeasure P] (hP : HasSmoothPosDensity d P)
    (fa : Za ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M) (fb : Zb ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M)
    (hfa : IsModelCoordinates fa) (hfb : IsModelCoordinates fb)
    (hC2 : DistinguishablePoints P) :
    ∀ η : Measure (Za × Zb),
      IsOptimalCoupling (lddLP (latentLaw P fa) (latentLaw P fb)) (latentLaw P fa) (latentLaw P fb) η ↔
        η = inducedCoupling (latentLaw P fa) (alignMap fa fb) := by
  classical
  letI : CompactSpace Za := fa.symm.toHomeomorph.compactSpace
  letI : CompactSpace Zb := fb.symm.toHomeomorph.compactSpace
  have diagonal (ν : Measure ℝ) : w2sq ν ν = 0 := by
    let g : ℝ → ℝ × ℝ := fun x => (x,x)
    have hg : Measurable g := measurable_id.prodMk measurable_id
    have hc : ν.map g ∈ couplings ν ν := by
      constructor
      · rw [Measure.map_map measurable_fst hg]
        exact Measure.map_id
      · rw [Measure.map_map measurable_snd hg]
        exact Measure.map_id
    apply le_antisymm _ (bot_le)
    unfold w2sq
    refine (iInf₂_le (ν.map g) hc).trans ?_
    rw [lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal ((p.1-p.2)^2)) (by fun_prop) hg]
    simp [g]
  have zero_graph (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T) :
      lddLP μ ν (inducedCoupling μ T) = 0 := by
    have hg : ∀ᵐ p ∂(inducedCoupling μ T), p.2 = T p.1 := by
      apply (ae_map_iff (measurable_id.prodMk h.2.1.continuous.measurable).aemeasurable
        (isClosed_eq continuous_snd (h.2.1.continuous.comp continuous_fst)).measurableSet).mpr
      exact Eventually.of_forall fun _ => rfl
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hg] with p hp
    change w2sq (distLaw μ p.1) (distLaw ν p.2) = 0
    rw [hp, ← h.2.2]
    unfold distLaw
    rw [Measure.map_map (g := fun y => dist (T p.1) y) (by fun_prop) h.2.1.continuous.measurable]
    simpa only [Function.comp_def, h.2.1.dist_eq] using diagonal (μ.map (dist p.1))
  have H : Isometry (⇑fa) ∧ Isometry (⇑fb) := by
    constructor
    · have speed (c : unitInterval → Za) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fa ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
        rw [mfderiv_comp_apply t (fa.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
        apply enorm_eq_iff_norm_eq.mpr
        let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
        have h := hfa (c t) v v
        let w := mfderiv (𝓡∂ d) (𝓡∂ d) fa (c t) v
        change inner ℝ v v = inner ℝ w w at h
        simp only [real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
      intro x y
      simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
      apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
      · let δ := γ.map fa.continuous
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.contMDiff.of_le (by simp)).comp hγ
        refine (iInf₂_le δ hδ).trans ?_
        exact lintegral_mono fun t => (speed γ hγ t).le
      · let δ : Path x y := (γ.map fa.symm.continuous).cast (by simp) (by simp)
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.symm.contMDiff.of_le (by simp)).comp hγ
        have he : ⇑fa ∘ ⇑δ = ⇑γ := by funext t; exact fa.apply_symm_apply _
        refine (iInf₂_le δ hδ).trans ?_
        apply lintegral_mono
        intro t
        exact ((speed δ hδ t).symm.trans (congrArg (fun f : unitInterval → M =>
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) f t 1‖ₑ) he)).le
    · have speed (c : unitInterval → Zb) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fb ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
        rw [mfderiv_comp_apply t (fb.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
        apply enorm_eq_iff_norm_eq.mpr
        let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
        have h := hfb (c t) v v
        let w := mfderiv (𝓡∂ d) (𝓡∂ d) fb (c t) v
        change inner ℝ v v = inner ℝ w w at h
        simp only [real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
      intro x y
      simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
      apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
      · let δ := γ.map fb.continuous
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.contMDiff.of_le (by simp)).comp hγ
        refine (iInf₂_le δ hδ).trans ?_
        exact lintegral_mono fun t => (speed γ hγ t).le
      · let δ : Path x y := (γ.map fb.symm.continuous).cast (by simp) (by simp)
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.symm.contMDiff.of_le (by simp)).comp hγ
        have he : ⇑fb ∘ ⇑δ = ⇑γ := by funext t; exact fb.apply_symm_apply _
        refine (iInf₂_le δ hδ).trans ?_
        apply lintegral_mono
        intro t
        exact ((speed δ hδ t).symm.trans (congrArg (fun f : unitInterval → M =>
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) f t 1‖ₑ) he)).le
  have hA : IsMMIso (latentLaw P fa) (latentLaw P fb) (alignMap fa fb) := by
    have hs : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (alignMap fa fb) := fb.symm.contMDiff.comp fa.contMDiff
    have hm : (latentLaw P fa).map (alignMap fa fb) = latentLaw P fb := by
      unfold latentLaw
      rw [Measure.map_map hs.continuous.measurable fa.symm.continuous.measurable]
      congr 1
      ext x
      simp [alignMap]
    refine ⟨fb.symm.bijective.comp fa.bijective, ?_, hm⟩
    intro x y
    change edist (alignMap fa fb x) (alignMap fa fb y) = edist x y
    rw [← H.2.edist_eq (alignMap fa fb x) (alignMap fa fb y)]
    simpa [alignMap] using H.1.edist_eq x y
  have graph (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T) :
      inducedCoupling μ T ∈ couplings μ ν := by
    have hm : Measurable (fun x => (x, T x)) := measurable_id.prodMk h.2.1.continuous.measurable
    constructor
    · unfold inducedCoupling
      rw [Measure.map_map measurable_fst hm]
      exact Measure.map_id
    · unfold inducedCoupling
      rw [Measure.map_map measurable_snd hm]
      exact h.2.2
  have gap (γ : Measure (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
      (hd : ∀ p, (f p - g p)^2 = (p.1 - p.2)^2) (r s : ℝ) (hrs : r < s) :
      ENNReal.ofReal ((s-r)^2) * (γ (f ⁻¹' Iic r) - γ (g ⁻¹' Iic s)) ≤
        ∫⁻ p, ENNReal.ofReal ((p.1-p.2)^2) ∂γ := by
    let E := (f ⁻¹' Iic r) \ (g ⁻¹' Iic s)
    have hE : MeasurableSet E := (hf measurableSet_Iic).diff (hg measurableSet_Iic)
    have hmass : γ (f ⁻¹' Iic r) - γ (g ⁻¹' Iic s) ≤ γ E := by
      apply tsub_le_iff_right.mpr
      refine (measure_mono (t := E ∪ (g ⁻¹' Iic s)) ?_).trans (measure_union_le _ _)
      intro p hp
      by_cases h : p ∈ g ⁻¹' Iic s
      · exact Or.inr h
      · exact Or.inl ⟨hp,h⟩
    refine (mul_le_mul_right hmass _).trans ?_
    rw [← lintegral_indicator_const hE]
    apply lintegral_mono
    intro p
    by_cases h : p ∈ E
    · rw [indicator_of_mem h]
      change ENNReal.ofReal ((s-r)^2) ≤ ENNReal.ofReal ((p.1-p.2)^2)
      rw [← hd p]
      apply ENNReal.ofReal_le_ofReal
      have ha : f p ≤ r := h.1
      have hb : s < g p := lt_of_not_ge h.2
      nlinarith [sq_nonneg (g p - f p - (s-r)), mul_nonneg (sub_nonneg.mpr hrs.le)
        (show 0 ≤ g p - f p - (s-r) by linarith)]
    · rw [indicator_of_notMem h]
      exact bot_le
  have lawA (x : Za) : distLaw (latentLaw P fa) x = distLaw P (fa x) := by
    unfold distLaw latentLaw
    rw [Measure.map_map (g := fun y => dist x y) (by fun_prop) fa.symm.continuous.measurable]
    congr 1
    funext y
    simpa using (H.1.dist_eq x (fa.symm y)).symm
  have lawB (x : Zb) : distLaw (latentLaw P fb) x = distLaw P (fb x) := by
    unfold distLaw latentLaw
    rw [Measure.map_map (g := fun y => dist x y) (by fun_prop) fb.symm.continuous.measurable]
    congr 1
    funext y
    simpa using (H.2.dist_eq x (fb.symm y)).symm
  intro η
  constructor
  · rintro ⟨hc,hm⟩
    let a : Za × Zb → M := fun p => fa p.1
    let b : Za × Zb → M := fun p => fb p.2
    have ha : Measurable a := fa.continuous.measurable.comp measurable_fst
    have hb : Measurable b := fb.continuous.measurable.comp measurable_snd
    let F (x : M) (r : ℝ) := P {y | dist x y ≤ r}
    have hF (r : ℝ) : Measurable (fun x => F x r) :=
      measurable_measure_prodMk_left (s := {p : M × M | dist p.1 p.2 ≤ r})
        (measurableSet_le measurable_dist measurable_const)
    have hmap (x : M) (r : ℝ) : (distLaw P x) (Iic r) = F x r :=
      Measure.map_apply (by fun_prop : Measurable (fun y => dist x y)) measurableSet_Iic
    have hz := hm _ (graph _ _ _ hA)
    rw [zero_graph _ _ _ hA] at hz
    have hz' : (∫⁻ p, w2sq (distLaw P (a p)) (distLaw P (b p)) ∂η) ≤ 0 := by
      simpa only [lddLP, lddCost, lawA, lawB, a, b] using hz
    have cmp (u v : Za × Zb → M) (hu : Measurable u) (hv : Measurable v)
        (f g : ℝ × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
        (hd : ∀ p, (f p - g p)^2 = (p.1-p.2)^2)
        (hfg : ∀ p γ, γ ∈ couplings (distLaw P (a p)) (distLaw P (b p)) →
          γ.map f = distLaw P (u p) ∧ γ.map g = distLaw P (v p)) :
        ∀ᵐ p ∂η, ∀ r s : ℚ, r < s → F (u p) r ≤ F (v p) s := by
      apply ae_all_iff.mpr
      intro r
      apply ae_all_iff.mpr
      intro s
      by_cases h : r < s
      · have hrs : (r : ℝ) < s := by exact_mod_cast h
        let k := ENNReal.ofReal (((s : ℝ)-r)^2)
        have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (sub_pos.mpr hrs))).ne'
        have hm' : Measurable (fun p => k * (F (u p) r - F (v p) s)) :=
          measurable_const.mul (((hF r).comp hu).sub ((hF s).comp hv))
        have hz'' : (∫⁻ p, k * (F (u p) r - F (v p) s) ∂η) = 0 := by
          apply le_antisymm _ bot_le
          refine (lintegral_mono ?_).trans hz'
          intro p
          apply le_iInf₂
          intro γ hγ
          obtain ⟨hu',hv'⟩ := hfg p γ hγ
          change k * (F (u p) r - F (v p) s) ≤ _
          rw [← hmap, ← hmap, ← hu', ← hv', Measure.map_apply hf measurableSet_Iic,
            Measure.map_apply hg measurableSet_Iic]
          exact gap γ f g hf hg hd r s hrs
        filter_upwards [(lintegral_eq_zero_iff hm').mp hz''] with p hp
        intro _
        exact tsub_eq_zero_iff_le.mp ((mul_eq_zero.mp hp).resolve_left hk)
      · exact Eventually.of_forall fun _ h' => (h h').elim
    have hab := cmp a b ha hb Prod.fst Prod.snd measurable_fst measurable_snd (fun _ => rfl)
      (fun _ _ h => h)
    have hba := cmp b a hb ha Prod.snd Prod.fst measurable_snd measurable_fst (fun p => by ring)
      (fun _ _ h => ⟨h.2,h.1⟩)
    have extend (x y : M) (h : ∀ q s : ℚ, q < s → F x q ≤ F y s) (r : ℝ) :
        F x r ≤ F y r := by
      let Q := {s : ℚ // r < (s : ℝ)}
      obtain ⟨s,hs⟩ := exists_rat_gt r
      letI : Nonempty Q := ⟨⟨s,hs⟩⟩
      let S (q : Q) := {z : M | dist y z ≤ (q.val : ℝ)}
      have mono : Monotone S := fun i j hij z hz => le_trans hz (by exact_mod_cast hij : (i.val : ℝ) ≤ j.val)
      have he : {z : M | dist y z ≤ r} = ⋂ q, S q := by
        ext z
        simp only [mem_setOf_eq, mem_iInter, S]
        constructor
        · exact fun hz q => hz.trans q.property.le
        · intro H'
          by_contra! hn
          obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hn
          exact hq'.not_ge (H' ⟨q,hq⟩)
      change F x r ≤ P {z | dist y z ≤ r}
      rw [he, mono.measure_iInter (fun q => (measurableSet_le (by fun_prop : Measurable (dist y)) measurable_const).nullMeasurableSet)
        ⟨⟨s,hs⟩, measure_ne_top _ _⟩]
      apply le_iInf
      intro t
      obtain ⟨q,hq,hqt⟩ := exists_rat_btwn t.property
      exact (measure_mono (fun z hz => le_trans hz hq.le)).trans (h q t.val (by exact_mod_cast hqt))
    have hpush : η.map a = P := by
      change η.map (⇑fa ∘ Prod.fst) = P
      rw [← Measure.map_map fa.continuous.measurable measurable_fst, hc.1]
      unfold latentLaw
      rw [Measure.map_map fa.continuous.measurable fa.symm.continuous.measurable]
      simpa [Function.comp_def] using (Measure.map_id (μ := P))
    have hout : ∀ᵐ p ∂η, a p ∉ collisionSet P := by
      apply ae_of_ae_map (μ := η) (p := fun x => x ∉ collisionSet P) ha.aemeasurable
      rw [hpush]
      apply ae_iff.mpr
      simpa only [DistinguishablePoints, not_not, Set.ofPred_mem_eq] using hC2
    have heq : ∀ᵐ p ∂η, p.2 = alignMap fa fb p.1 := by
      filter_upwards [hab,hba,hout] with p h1 h2 h3
      have heq : b p = a p := by
        by_contra hn
        apply h3
        refine ⟨b p,hn,?_⟩
        funext r
        have he := le_antisymm (extend _ _ h2 r) (extend _ _ h1 r)
        simpa only [ldd, F, Metric.closedBall, dist_comm] using congrArg ENNReal.toReal he
      exact fb.injective (by simpa [alignMap, a, b] using heq)
    unfold inducedCoupling
    rw [← hc.1, Measure.map_map (g := fun x => (x, alignMap fa fb x)) (measurable_id.prodMk hA.2.1.continuous.measurable) measurable_fst]
    conv_lhs => rw [← Measure.map_id (μ := η)]
    apply Measure.map_congr
    filter_upwards [heq] with p hp
    exact Prod.ext rfl hp
  · rintro rfl
    refine ⟨graph _ _ _ hA, fun _ _ => ?_⟩
    rw [zero_graph _ _ _ hA]
    exact bot_le

end IdentifiableAlignment
