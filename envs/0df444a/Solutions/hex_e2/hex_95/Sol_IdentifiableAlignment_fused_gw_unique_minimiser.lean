-- Prove2me | solution 1 for IdentifiableAlignment.fused_gw_unique_minimiser
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:18:18.970521+00:00
-- url     : https://prove2.me/submissions/aa47489f-35cc-4449-86c6-04db93fe9504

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
    (hC1 : SymmetryBreaking P) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ η : Measure (Za × Zb),
      IsOptimalCoupling (fusedCost β (latentLaw P fa) (latentLaw P fb)) (latentLaw P fa) (latentLaw P fb) η ↔
        η = inducedCoupling (latentLaw P fa) (alignMap fa fb) := by
  have hzero (η : Measure (Za × Zb))
      (hz : fusedCost β (latentLaw P fa) (latentLaw P fb) η = 0) : gwCost η = 0 := by
    unfold fusedCost at hz
    have hw : ENNReal.ofReal (1 - β) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hβ1)).ne'
    exact (mul_eq_zero.mp (add_eq_zero.mp hz).1).resolve_left hw
  letI : CompactSpace Za := fa.symm.toHomeomorph.compactSpace
  letI : CompactSpace Zb := fb.symm.toHomeomorph.compactSpace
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
  have hia : Isometry (⇑fa.symm) := fun x y => by
    rw [← H.1.edist_eq]; simp
  have hib : Isometry (⇑fb.symm) := fun x y => by
    rw [← H.2.edist_eq]; simp
  have ma : (latentLaw P fa).map fa = P := by
    unfold latentLaw
    rw [Measure.map_map fa.continuous.measurable fa.symm.continuous.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ := P))
  have mb : (latentLaw P fb).map fb = P := by
    unfold latentLaw
    rw [Measure.map_map fb.continuous.measurable fb.symm.continuous.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ := P))
  have conj (T : Za → Zb) : IsMMIso (latentLaw P fa) (latentLaw P fb) T ↔
      ∃ S : M → M, IsSymmetry P S ∧ T = ⇑fb.symm ∘ S ∘ ⇑fa := by
    constructor
    · rintro ⟨bij, hi, hm⟩
      refine ⟨⇑fb ∘ T ∘ ⇑fa.symm, ⟨fb.bijective.comp (bij.comp fa.symm.bijective),
        H.2.comp (hi.comp hia), ?_⟩, ?_⟩
      · rw [← Measure.map_map fb.continuous.measurable (hi.continuous.measurable.comp fa.symm.continuous.measurable),
          ← Measure.map_map hi.continuous.measurable fa.symm.continuous.measurable]
        change ((latentLaw P fa).map T).map fb = P
        rw [hm, mb]
      · ext x
        simp [Function.comp_def]
    · rintro ⟨S, ⟨bij, hi, hm⟩, rfl⟩
      refine ⟨fb.symm.bijective.comp (bij.comp fa.bijective), hib.comp (hi.comp H.1), ?_⟩
      rw [← Measure.map_map fb.symm.continuous.measurable (hi.continuous.measurable.comp fa.continuous.measurable),
          ← Measure.map_map hi.continuous.measurable fa.continuous.measurable, ma, hm]
      rfl
  have hA : IsMMIso (latentLaw P fa) (latentLaw P fb) (alignMap fa fb) :=
    (conj _).mpr ⟨id, ⟨Function.bijective_id, isometry_id, Measure.map_id⟩, rfl⟩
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
    rw [Measure.map_map (show Measurable (fun y : Zb => dist (T p.1) y) by fun_prop) h.2.1.continuous.measurable]
    simpa only [Function.comp_def, h.2.1.dist_eq] using diagonal (μ.map (dist p.1))
  have zero_gw (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T) :
      gwCost (inducedCoupling μ T) = 0 := by
    have hg : ∀ᵐ p ∂(inducedCoupling μ T), p.2 = T p.1 := by
      apply (ae_map_iff (measurable_id.prodMk h.2.1.continuous.measurable).aemeasurable
        (isClosed_eq continuous_snd (h.2.1.continuous.comp continuous_fst)).measurableSet).mpr
      exact Eventually.of_forall fun _ => rfl
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hg] with p hp
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hg] with q hq
    simp [hp, hq, h.2.1.dist_eq]
  have hz : fusedCost β (latentLaw P fa) (latentLaw P fb)
      (inducedCoupling (latentLaw P fa) (alignMap fa fb)) = 0 := by
    simp [fusedCost, zero_gw _ _ _ hA, zero_graph _ _ _ hA]
  intro η
  constructor
  · intro ho
    obtain ⟨hc, hmin⟩ := ho
    have hη := hzero η (le_antisymm ((hmin _ (graph _ _ _ hA)).trans hz.le) (bot_le))
    haveI : IsProbabilityMeasure (η.map Prod.fst) := by
      rw [hc.1]
      exact Measure.isProbabilityMeasure_map fa.symm.continuous.measurable.aemeasurable
    haveI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_of_map Prod.fst
    let D (p q : Za × Zb) := ENNReal.ofReal ((dist p.1 q.1 - dist p.2 q.2)^2)
    have hm : Measurable (Function.uncurry D) := by unfold D Function.uncurry; fun_prop
    have hz1 := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right hm)).mp hη
    have onSupport : ∀ p ∈ η.support, ∀ q ∈ η.support, dist p.1 q.1 = dist p.2 q.2 := by
      have ae1 : ∀ᵐ p ∂η, ∀ q ∈ η.support, dist p.1 q.1 = dist p.2 q.2 := by
        filter_upwards [hz1] with p hp
        have ae2 := (lintegral_eq_zero_iff (f := D p) (by unfold D; fun_prop)).mp hp
        apply η.support_subset_of_isClosed (t := {q | dist p.1 q.1 = dist p.2 q.2})
          (isClosed_eq (continuous_const.dist continuous_fst) (continuous_const.dist continuous_snd))
        filter_upwards [ae2] with q hq
        change ENNReal.ofReal ((dist p.1 q.1 - dist p.2 q.2)^2) = 0 at hq
        exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
          (le_antisymm (ENNReal.ofReal_eq_zero.mp hq) (sq_nonneg _)))
      intro p hp q hq
      apply η.support_subset_of_isClosed (t := {p | dist p.1 q.1 = dist p.2 q.2})
        (isClosed_eq (continuous_fst.dist continuous_const) (continuous_snd.dist continuous_const)) _ hp
      filter_upwards [ae1] with r hr using hr q hq
    suffices full : P.support = univ by
      have proj (U : Set Za) (hU : IsClosed U) (hu : U ∈ ae (latentLaw P fa)) : ∀ x, x ∈ U := by
        have hh := (ae_map_iff fa.symm.continuous.measurable.aemeasurable hU.measurableSet).mp hu
        have hs := P.support_subset_of_isClosed (hU.preimage fa.symm.continuous) hh
        intro x
        simpa using hs (show fa x ∈ P.support by rw [full]; trivial)
      have projb (U : Set Zb) (hU : IsClosed U) (hu : U ∈ ae (latentLaw P fb)) : ∀ x, x ∈ U := by
        have hh := (ae_map_iff fb.symm.continuous.measurable.aemeasurable hU.measurableSet).mp hu
        have hs := P.support_subset_of_isClosed (hU.preimage fb.symm.continuous) hh
        intro x
        simpa using hs (show fb x ∈ P.support by rw [full]; trivial)
      have covA : ∀ x, x ∈ Prod.fst '' η.support := by
        apply proj _ ((η.isClosed_support.isCompact.image continuous_fst).isClosed)
        rw [← hc.1]
        apply (ae_map_iff measurable_fst.aemeasurable
          ((η.isClosed_support.isCompact.image continuous_fst).isClosed.measurableSet)).mpr
        filter_upwards [η.support_mem_ae] with p hp using mem_image_of_mem _ hp
      have covB : ∀ y, y ∈ Prod.snd '' η.support := by
        apply projb _ ((η.isClosed_support.isCompact.image continuous_snd).isClosed)
        rw [← hc.2]
        apply (ae_map_iff measurable_snd.aemeasurable
          ((η.isClosed_support.isCompact.image continuous_snd).isClosed.measurableSet)).mpr
        filter_upwards [η.support_mem_ae] with p hp using mem_image_of_mem _ hp
      classical
      let T (x : Za) : Zb := (covA x).choose.2
      have hT (x : Za) : (x,T x) ∈ η.support := by
        obtain ⟨hs,he⟩ := (covA x).choose_spec
        exact (congrArg (fun z => (z,T x)) he) ▸ hs
      have hi : Isometry T := Isometry.of_dist_eq fun x y => (onSupport _ (hT x) _ (hT y)).symm
      have eqT (p : Za × Zb) (hp : p ∈ η.support) : T p.1 = p.2 :=
        dist_eq_zero.mp (by simpa using (onSupport _ (hT p.1) p hp).symm)
      have surj : Function.Surjective T := by
        intro y
        obtain ⟨p,hp,rfl⟩ := covB y
        exact ⟨_,eqT p hp⟩
      have hmT : (latentLaw P fa).map T = latentLaw P fb := by
        rw [← hc.1, Measure.map_map hi.continuous.measurable measurable_fst, ← hc.2]
        exact Measure.map_congr ((show ∀ᵐ p ∂η, p ∈ η.support from η.support_mem_ae).mono eqT)
      have hgT : η = inducedCoupling (latentLaw P fa) T := by
        unfold inducedCoupling
        rw [← hc.1, Measure.map_map (show Measurable (fun x => (x,T x)) from measurable_id.prodMk hi.continuous.measurable) measurable_fst]
        calc
          η = η.map id := Measure.map_id.symm
          _ = η.map ((fun x => (x,T x)) ∘ Prod.fst) := by
            apply Measure.map_congr
            filter_upwards [η.support_mem_ae] with p hp
            exact Prod.ext rfl (eqT p hp).symm
      obtain ⟨S,hS,e⟩ := (conj T).mp ⟨⟨hi.injective,surj⟩,hi,hmT⟩
      rw [hC1 S hS] at e
      exact hgT.trans (congrArg (inducedCoupling (latentLaw P fa)) e)
    obtain ⟨ρ, hρ, hρP⟩ := hP
    have hac : (Measure.hausdorffMeasure d : Measure M) ≪ P := by
      rw [hρP]
      exact withDensity_absolutelyContinuous' hρ.1.continuous.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hρ.2 x)).ne')
    apply eq_univ_of_forall
    intro x
    rw [Measure.mem_support_iff_forall]
    intro U hU
    by_contra! hnull
    have hn := hac (le_antisymm hnull bot_le)
    let E := EuclideanSpace ℝ (Fin d)
    let F := extChartAt (𝓡∂ d) x
    letI (z : E) := normedAddCommGroupTangentSpaceVectorSpace z
    letI (z : E) := normedSpaceTangentSpaceVectorSpace z
    haveI : IsContinuousRiemannianBundle E (fun z : M => TangentSpace (𝓡∂ d) z) := by
      obtain ⟨g,hg,he⟩ := (inferInstance : IsContMDiffRiemannianBundle (𝓡∂ d) ∞ E
        (fun z : M => TangentSpace (𝓡∂ d) z)).exists_contMDiff
      exact ⟨g,hg.continuous,he⟩
    obtain ⟨C,hC,hbound⟩ := eventually_enorm_mfderiv_extChartAt_lt (𝓡∂ d) x
    obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hbound (chart_source_mem_nhds (EuclideanHalfSpace d) x))
    let V := U ∩ Metric.ball x (R/4)
    have hv : V ∈ 𝓝 x := inter_mem hU (Metric.ball_mem_nhds _ (by linarith))
    have lip : LipschitzOnWith C F V := by
      intro a ha b hb
      by_contra! hbad
      have hab : edist a b < ENNReal.ofReal (R/2) := by
        rw [edist_dist]
        apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr
        have := dist_triangle_right a b x
        have ha' := ha.2
        have hb' := hb.2
        change dist a x < R/4 at ha'
        change dist b x < R/4 at hb'
        linarith
      have hh : edist a b < edist (F a) (F b) / C :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hC.ne')) (Or.inl ENNReal.coe_ne_top)).mpr
          (by simpa [mul_comm] using hbad)
      have hl := lt_min hab hh
      rw [IsRiemannianManifold.out (I := 𝓡∂ d)] at hl
      obtain ⟨γ,h0,h1,hγ,hL,-,-⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hl (zero_lt_one : (0:ℝ)<1)
      have inside (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ Metric.ball x R := by
        have hd : edist a (γ t) < ENNReal.ofReal (R/2) := calc
          _ = _ := IsRiemannianManifold.out (I := 𝓡∂ d) _ _
          _ ≤ _ := Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl ht.1
          _ ≤ _ := Manifold.pathELength_mono le_rfl ht.2
          _ < _ := hL.trans_le (min_le_left _ _)
        rw [edist_dist] at hd
        have hd' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hd
        have ha' := ha.2
        change dist a x < R/4 at ha'
        exact (dist_triangle_left (γ t) x a).trans_lt (by linarith)
      let g := F ∘ γ
      have hg : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ,E) 1 g (Icc 0 1) :=
        contMDiffOn_extChartAt.comp hγ.contMDiffOn (fun t ht => (hball (inside t ht)).2)
      have hlen : edist (F a) (F b) ≤ C * Manifold.pathELength (𝓡∂ d) γ 0 1 := calc
        _ = ‖g 1 - g 0‖ₑ := by rw [edist_comm, edist_eq_enorm_sub]; simp [g,h0,h1]
        _ ≤ _ := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc (contMDiffOn_iff_contDiffOn.mp hg) zero_le_one
        _ = ∫⁻ t in Icc (0:ℝ) 1, ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) g (Icc 0 1) t 1‖ₑ := by
          simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
          rfl
        _ ≤ ∫⁻ t in Icc (0:ℝ) 1, C * ‖mfderivWithin 𝓘(ℝ) (𝓡∂ d) γ (Icc 0 1) t 1‖ₑ := by
          apply setLIntegral_mono' measurableSet_Icc
          intro t ht
          have hc' := hball (inside t ht)
          rw [show mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) g (Icc 0 1) t =
            (mfderiv (𝓡∂ d) 𝓘(ℝ,E) F (γ t)).comp (mfderivWithin 𝓘(ℝ) (𝓡∂ d) γ (Icc 0 1) t) from
            mfderiv_comp_mfderivWithin t (mdifferentiableAt_extChartAt hc'.2)
              ((hγ.mdifferentiable one_ne_zero).mdifferentiableOn _ ht)
              (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one _ ht))]
          exact (ContinuousLinearMap.le_opENorm (mfderiv (𝓡∂ d) 𝓘(ℝ,E) F (γ t)) ((mfderivWithin 𝓘(ℝ) (𝓡∂ d) γ (Icc 0 1) t) 1)).trans (mul_le_mul_of_nonneg_right hc'.1.le (zero_le))
        _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
      have ht := (ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hC.ne')) (Or.inl ENNReal.coe_ne_top)).mp
        (hL.trans_le (min_le_right _ _))
      exact (not_lt_of_ge hlen) (by simpa [mul_comm] using ht)
    have him := lip.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
    have hv0 := measure_mono_null (inter_subset_left : V ⊆ U) hn
    rw [hv0, mul_zero] at him
    have pre := extChartAt_preimage_mem_nhds (I := 𝓡∂ d) hv
    obtain ⟨W,hW,hoW,hxW⟩ := mem_nhds_iff.mp pre
    have hc := extChartAt_target_subset_closure_interior (I := 𝓡∂ d) (F.map_source (mem_extChartAt_source x))
    have hne := mem_closure_iff_nhds.mp hc W (hoW.mem_nhds hxW)
    have hs : W ∩ interior F.target ⊆ F '' V := by
      intro z hz
      exact ⟨F.symm z,hW hz.1,F.right_inv (interior_subset hz.2)⟩
    have hp := (hoW.inter isOpen_interior).measure_pos
      (Measure.hausdorffMeasure (Module.finrank ℝ E)) hne
    rw [show Module.finrank ℝ E = d from finrank_euclideanSpace_fin] at hp
    exact (not_lt_of_ge ((measure_mono hs).trans him)) hp
  · rintro rfl
    exact ⟨graph _ _ _ hA, fun _ _ => hz.trans_le (bot_le)⟩

end IdentifiableAlignment
