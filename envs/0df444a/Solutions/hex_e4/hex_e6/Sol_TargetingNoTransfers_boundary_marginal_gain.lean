-- Prove2me | solution 1 for TargetingNoTransfers.boundary_marginal_gain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:18:27.188499+00:00
-- url     : https://prove2.me/submissions/b1a5d3a9-22ac-4e80-a77d-e5c1047caa10

import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

private lemma groups_ae {N R : ℕ} (GP : GroupPrimitives N R) (r : Fin R) :
    ∀ᵐ θ ∂(GP.G r), θ ∈ simplex N := by
  have hmeas : MeasurableSet (simplex N) := by
    change MeasurableSet ({x : Pt N | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
    apply MeasurableSet.inter
    · simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) (by fun_prop))
    · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (ae_restrict_mem hmeas).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma weight_int {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (i : Fin N) : Integrable (fun θ => GP.lam r θ * θ i) (GP.G r) := by
  letI := hGP.2.2.2.2.2.1 r
  obtain ⟨hm,hn,C,hC⟩ := hGP.2.2.2.2.2.2.1 r
  apply Integrable.of_bound (by fun_prop) C
  filter_upwards [groups_ae GP r] with θ ht
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _ ht) (ht.1 i))]
  have h1 : θ i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
  exact (mul_le_of_le_one_right (hn _ ht) h1).trans (hC _ ht)


private lemma projMeas {N : ℕ} (B : Finset (Fin N)) : Measurable (projFace B) := by
  unfold projFace mk
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  split <;> fun_prop

private lemma pos_mean {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (i : Fin N) : 0 < etaGroup GP r i := by
  classical
  letI := hGP.2.2.2.2.2.1 r
  let B : Finset (Fin N) := {i}
  have hm := projMeas B
  obtain ⟨_,lamB,hmL,_,hpos,heq⟩ := hGP.2.2.2.2.2.2.2 r B (Finset.singleton_nonempty _)
  have hh : ∀ᵐ θ ∂(GP.G r), 0 < lamB (projFace B θ) :=
    (ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const hmL)).1 hpos
  have hh' : ∀ᵐ θ ∂(GP.G r), 0 < ((GP.G r)[fun θ => GP.lam r θ * θ i |
      MeasurableSpace.comap (projFace B) inferInstance]) θ := by
    filter_upwards [hh,heq] with θ hθ ht
    rw [ht] at hθ
    simpa only [B, Finset.sum_singleton] using hθ
  unfold etaGroup
  rw [← integral_condExp hm.comap_le]
  apply (integral_pos_iff_support_of_nonneg_ae (hh'.mono fun θ ht => ht.le) integrable_condExp).2
  have hfull := measure_congr (s := Function.support ((GP.G r)[fun θ => GP.lam r θ * θ i |
      MeasurableSpace.comap (projFace B) inferInstance])) (t := Set.univ) (hh'.mono fun θ ht => propext ⟨fun _ => True.intro, fun _ => ht.ne'⟩)
  rw [hfull,measure_univ]; norm_num

private lemma pos_coord {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (i : Fin N) : ∀ᵐ θ ∂(GP.G r), 0 < θ i := by
  classical
  let B : Finset (Fin N) := {i}
  obtain ⟨⟨gB,gradB,heq,_⟩,_⟩ := hGP.2.2.2.2.2.2.2 r B (Finset.singleton_nonempty _)
  have hm : MeasurableSet {θ : Pt N | θ i = 1} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hsubset : face B ⊆ {θ : Pt N | θ i = 1} := by
    intro θ ht
    have h1 := ht.1.2
    have hh (j) (hj : j ≠ i) : θ j = 0 := ht.2 j (by simpa [B] using hj)
    change θ i = 1
    rwa [Finset.sum_eq_single i (fun j _ hj => hh j hj) (by simp)] at h1
  have hface : ∀ᵐ θ ∂(GP.G r).map (projFace B), θ i = 1 := by
    rw [heq]
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    rw [ae_iff]
    have hc : MeasurableSet {a : Pt N | ¬ a i = 1} := hm.compl
    rw [Measure.restrict_apply hc]
    have hn : {θ : Pt N | ¬ θ i = 1} ∩ face B = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun θ ht => ht.1 (hsubset ht.2))
    rw [hn,measure_empty]
  have hh := (ae_map_iff (projMeas B).aemeasurable hm).1 hface
  filter_upwards [groups_ae GP r,hh] with θ ht h
  have hh' : θ i / θ i = 1 := by simpa [B,projFace,mk] using h
  exact lt_of_le_of_ne (ht.1 i) (fun e => by simp [← e] at hh')

private lemma cap_pos {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (j : Fin N) (a : ℝ) (ha : a < 1) :
    0 < GP.G r {θ | a < θ j} := by
  classical
  letI := hGP.2.2.2.2.2.1 r
  let B : Finset (Fin N) := Finset.univ
  have hface : face B = simplex N := by ext; simp [face,B]
  have hcard : B.card = N := by simp [B]
  obtain ⟨⟨gB,gradB,heq,hpos,hLp,_⟩,_⟩ := hGP.2.2.2.2.2.2.2 r B ⟨j,Finset.mem_univ _⟩
  have hid : projFace B =ᵐ[GP.G r] id := (groups_ae GP r).mono fun θ ht => by
    ext i; simp [projFace,B,mk,ht.2]
  rw [Measure.map_congr hid, Measure.map_id,hcard,hface] at heq
  rw [hcard,hface] at hpos hLp
  have habs : ((volH N).restrict (simplex N)) ≪ GP.G r := by
    rw [heq]; exact withDensity_absolutelyContinuous' hLp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (hpos.mono fun θ ht => (ENNReal.ofReal_pos.mpr ht).ne')
  let c := min (1/2 : ℝ) ((1-a)/2)
  have hc : 0 < c := lt_min (by norm_num) (by linarith)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num : (1/2:ℝ) ≤ 1)
  have hca : a < 1-c := by have : c ≤ (1-a)/2 := min_le_right _ _; linarith
  let f := AffineMap.homothety (basisVec j) c
  have hf (θ : Pt N) (i : Fin N) : f θ i = c * (θ i - basisVec j i) + basisVec j i := by
    rfl
  have sub : f '' simplex N ⊆ {θ : Pt N | a < θ j} ∩ simplex N := by
    rintro _ ⟨θ,ht,rfl⟩
    have h1 : basisVec j j = 1 := by simp [basisVec,mk]
    constructor
    · change a < f θ j
      rw [hf,h1]; nlinarith [mul_nonneg hc.le (ht.1 j)]
    · constructor
      · intro i
        rw [hf]
        by_cases hi : i = j
        · subst i; rw [h1]; nlinarith [mul_nonneg hc.le (ht.1 j)]
        · simp [basisVec,mk,hi,mul_nonneg hc.le (ht.1 i)]
      · simp_rw [hf,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
        simp [basisVec,mk,ht.2]
  by_contra! hn
  have H := habs (le_antisymm hn bot_le)
  rw [Measure.restrict_apply (measurableSet_lt (by fun_prop) (by fun_prop))] at H
  have Himage := measure_mono_null sub H
  have hscale : volH N (f '' simplex N) =
      (‖c‖₊ : ENNReal) ^ ((N-1 : ℕ) : ℝ) * volH N (simplex N) := by
    simp only [volH,hausdorffNorm,Measure.smul_apply,f,
      hausdorffMeasure_homothety_image (Nat.cast_nonneg _) _ hc.ne', smul_eq_mul]
    simp only [ENNReal.smul_def,smul_eq_mul,ENNReal.coe_rpow_of_nonneg _ (Nat.cast_nonneg _)]
    ac_rfl
  rw [hscale,mul_eq_zero] at Himage
  rcases Himage with bad | hz
  · simpa [ENNReal.rpow_natCast, hc.ne'] using bad
  · have H0 : ((volH N).restrict (simplex N)) Set.univ = 0 := by simpa using hz
    have := withDensity_absolutelyContinuous _ (fun θ => ENNReal.ofReal (GP.g r θ)) H0
    change GP.G r Set.univ = 0 at this
    simp at this
private lemma bounded_welfares {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (cap : Pt N) :
    BddAbove (objective1 (GP.G r) (GP.lam r) '' {x | IsFeasible1 (GP.G r) cap x}) := by
  classical
  obtain ⟨_,_,_,_,_,_,hlam,_⟩ := hGP
  obtain ⟨_, hnon, C, hC⟩ := hlam r
  have hAE := groups_ae GP r
  have hmax (θ : Pt N) (hθ : θ ∈ simplex N) (i : Fin N) : GP.lam r θ * θ i ≤ vGroup GP r i := by
    unfold vGroup
    refine le_csSup ?_ ⟨θ,hθ,rfl⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : t i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    exact (mul_le_of_le_one_right (hnon t ht) ht1).trans (hC t ht)
  have hpos (i : Fin N) : 0 ≤ vGroup GP r i := by
    have he : basisVec i ∈ simplex N := by
      constructor
      · intro j; simp [basisVec,mk]; split <;> norm_num
      · simp [basisVec,mk]
    exact (mul_nonneg (hnon _ he) (he.1 i)).trans (hmax _ he i)
  refine ⟨∑ i, vGroup GP r i * cap i, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hint (i : Fin N) := (hx.2.2 i).1.const_mul (vGroup GP r i)
  calc
    _ ≤ ∫ θ, ∑ i, vGroup GP r i * x θ i ∂(GP.G r) := by
      refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ (fun i _ => hint i)) ?_
      · filter_upwards [hAE] with θ ht
        exact mul_nonneg (hnon θ ht) (Finset.sum_nonneg fun i _ => mul_nonneg (ht.1 i) (hx.1 θ ht i))
      · filter_upwards [hAE] with θ ht
        simp only [dot,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hmax θ ht i) (hx.1 θ ht i)
    _ = _ := integral_finsetSum _ (fun i _ => hint i)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hx.2.2 i).2 (hpos i)

private lemma eta_dot {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (z : Pt N) :
    objective1 (GP.G r) (GP.lam r) (fun _ => z) = ∑ i, z i * etaGroup GP r i := by
  unfold objective1 dot
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (weight_int GP hGP r i).mul_const (z i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const,mul_comm]; rfl

private lemma objective_int {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (r : Fin R)
    (x' : Pt N → Pt N) (hi : ∀ i, Integrable (fun θ => x' θ i) (GP.G r)) :
      Integrable (fun θ => GP.lam r θ * dot θ (x' θ)) (GP.G r) := by
    obtain ⟨hm,hn,C,hC⟩ := hGP.2.2.2.2.2.2.1 r
    simp only [dot,Finset.mul_sum,← mul_assoc]
    apply integrable_finsetSum
    intro i _
    apply (hi i).bdd_mul (c := C) (by fun_prop)
    filter_upwards [groups_ae GP r] with θ ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _ ht) (ht.1 i))]
    have h1 : θ i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    exact (mul_le_of_le_one_right (hn _ ht) h1).trans (hC _ ht)

private lemma dot_add {N : ℕ} (a b c : Pt N) : dot a (b+c) = dot a b + dot a c := by
  simp [dot,mul_add,Finset.sum_add_distrib]

private lemma objective_translate {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (x : Pt N → Pt N) (hx : ∀ i, Integrable (fun θ => x θ i) (GP.G r)) (d : Pt N) :
    objective1 (GP.G r) (GP.lam r) (fun θ => x θ+d) =
      objective1 (GP.G r) (GP.lam r) x + ∑ i, d i * etaGroup GP r i := by
  letI := hGP.2.2.2.2.2.1 r
  rw [← eta_dot GP hGP r d]
  simp only [objective1, dot_add,mul_add,
    integral_add (objective_int GP hGP r x hx) (objective_int GP hGP r (fun _ => d) (fun i => integrable_const _))]

private lemma near_saturated {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s : Pt N) (hs : ∀ i, 0 ≤ s i) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Pt N → Pt N, IsFeasible1 (GP.G r) s x ∧
      (∀ i, ∫ θ, x θ i ∂(GP.G r) = s i) ∧
      value1 (GP.G r) (GP.lam r) s - ε < objective1 (GP.G r) (GP.lam r) x := by
  letI := hGP.2.2.2.2.2.1 r
  have zero : IsFeasible1 (GP.G r) s (fun _ => 0) :=
    ⟨fun _ _ _ => le_rfl,fun _ _ _ _ => le_rfl,fun i => ⟨by simp,by simpa using hs i⟩⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hw⟩ := exists_lt_of_lt_csSup
    (s := objective1 (GP.G r) (GP.lam r) '' {x | IsFeasible1 (GP.G r) s x}) ⟨_,_,zero,rfl⟩ (sub_lt_self _ hε)
  let d : Pt N := mk (fun i => s i - ∫ θ, x θ i ∂(GP.G r))
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (hx.2.2 i).2
  have hclear (i) : ∫ θ, (x θ + d) i ∂(GP.G r) = s i := by
    change ∫ θ, x θ i + d i ∂(GP.G r) = _
    rw [integral_add (hx.2.2 i).1 (integrable_const _)]
    simp [d,mk]
  refine ⟨fun θ => x θ+d,⟨fun θ ht i => add_nonneg (hx.1 θ ht i) (hd i),?_,
    fun i => ⟨(hx.2.2 i).1.add (integrable_const _),(hclear i).le⟩⟩,hclear,?_⟩
  · intro θ ht τ hτ
    simp [dot_add,hx.2.1 θ ht τ hτ]
  · rw [objective_translate GP hGP r x (fun i => (hx.2.2 i).1) d]
    exact hw.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (pos_mean GP hGP r i).le))

private lemma uniform_bound {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s : Pt N) : ∃ M : ℝ, 0 < M ∧ ∀ x, IsFeasible1 (GP.G r) s x →
      ∀ v ∈ simplex N, ∀ i, x v i ≤ M := by
  classical
  letI := hGP.2.2.2.2.2.1 r
  let G := GP.G r
  let E (i : Fin N) := ∫ θ : Pt N, θ i ∂G
  have hcoord (θ : Pt N) (ht : θ ∈ simplex N) (i) : θ i ≤ 1 :=
    ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
  have hi (i : Fin N) : Integrable (fun θ : Pt N => θ i) G := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [groups_ae GP r] with θ ht
    rw [Real.norm_eq_abs,abs_of_nonneg (ht.1 i)]; exact hcoord _ ht _
  have he (i) : 0 < E i := by
    have hp := pos_coord GP hGP r i
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ ht => ht.le) (hi i)).2
    have H : Function.support (fun θ : Pt N => θ i) =ᵐ[G] Set.univ :=
      hp.mono fun θ ht => propext ⟨fun _ => True.intro, fun _ => ht.ne'⟩
    rw [measure_congr H,measure_univ]; norm_num
  let K (i : Fin N) := |∑ j, s j| / E i
  have hn (i) : 0 ≤ K i := div_nonneg (abs_nonneg _) (he i).le
  refine ⟨1+∑ i, K i,by have := Finset.sum_nonneg (s := Finset.univ) fun i _ => hn i; linarith,?_⟩
  intro x hx θ ht i
  have H : ∀ᵐ v ∂G, v i * x θ i ≤ ∑ j, x v j := by
    filter_upwards [groups_ae GP r] with v hv
    calc
      _ ≤ dot v (x θ) := Finset.single_le_sum (fun j _ => mul_nonneg (hv.1 j) (hx.1 _ ht j)) (Finset.mem_univ i)
      _ ≤ dot v (x v) := hx.2.1 _ hv _ ht
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hx.1 _ hv j) (hcoord _ hv j)
  have hh := integral_mono_ae ((hi i).mul_const _) (integrable_finsetSum _ (fun j _ => (hx.2.2 j).1)) H
  rw [integral_mul_const,integral_finsetSum _ (fun j _ => (hx.2.2 j).1)] at hh
  have hb : x θ i ≤ K i := by
    apply (le_div_iff₀ (he i)).2
    rw [mul_comm]; exact hh.trans ((Finset.sum_le_sum (fun j _ => (hx.2.2 j).2)).trans (le_abs_self _))
  have hh' := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  linarith

private lemma unused {N R : ℕ} (GP : GroupPrimitives N R) (r : Fin R) (s : Pt N)
    (x : Pt N → Pt N) (hx : IsFeasible1 (GP.G r) s x) (i : Fin N) (hi : s i = 0) :
    ∀ᵐ θ ∂(GP.G r), x θ i = 0 := by
  have hn : 0 ≤ᵐ[GP.G r] fun θ => x θ i := (groups_ae GP r).mono fun θ ht => hx.1 θ ht i
  exact (integral_eq_zero_iff_of_nonneg_ae hn (hx.2.2 i).1).mp
    (le_antisymm ((hx.2.2 i).2.trans_eq hi) (integral_nonneg_of_ae hn))

private lemma freed_lower {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s : Pt N) (hs : ∀ i, 0 ≤ s i) (k : Fin N) (hk : 0 < s k) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, IsFeasible1 (GP.G r) s x → (∀ i, ∫ θ, x θ i ∂(GP.G r) = s i) →
      ∀ᵐ θ ∂(GP.G r), b ≤ ∑ i, x θ i * etaGroup GP r i := by
  classical
  letI := hGP.2.2.2.2.2.1 r
  let B := Finset.univ.filter (fun i => 0 < s i)
  have hB : B.Nonempty := ⟨k,by simp [B,hk]⟩
  obtain ⟨m,hm,hmin⟩ := B.exists_min_image (fun i => s i) hB
  have hm0 : 0 < s m := (Finset.mem_filter.mp hm).2
  obtain ⟨e,_,he⟩ := Finset.univ.exists_min_image (etaGroup GP r) (Finset.univ_nonempty_iff.mpr ⟨k⟩)
  have he0 := pos_mean GP hGP r e
  refine ⟨(s m/2) * etaGroup GP r e,by positivity,?_⟩
  intro x hx hclear
  have offers (i : Fin N) (hi : i ∈ B) : ∃ v ∈ simplex N, s m/2 ≤ x v i := by
    by_contra! h
    have hle := integral_mono_ae (hx.2.2 i).1 (integrable_const (s m/2))
      ((groups_ae GP r).mono fun v hv => (h v hv).le)
    rw [hclear] at hle
    simp at hle
    linarith [hmin i hi]
  have ha : ∀ᵐ θ ∂(GP.G r), ∀ i, i ∉ B → x θ i = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i ∈ B
    · simp [hi]
    have hs0 : s i = 0 := le_antisymm (by simpa [B] using hi) (hs i)
    exact (unused GP r s x hx i hs0).mono fun θ h _ => h
  filter_upwards [ha,groups_ae GP r, pos_coord GP hGP r k] with θ hoff ht hkθ
  obtain ⟨i,hi,hmax⟩ := B.exists_max_image (fun l => θ l) hB
  have hiθ := hkθ.trans_le (hmax k (by simp [B,hk]))
  obtain ⟨v,hv,hi'⟩ := offers i hi
  have hl : θ i * (s m/2) ≤ dot θ (x θ) := calc
    _ ≤ θ i * x v i := mul_le_mul_of_nonneg_left hi' (ht.1 i)
    _ ≤ dot θ (x v) := Finset.single_le_sum (fun l _ => mul_nonneg (ht.1 l) (hx.1 _ hv l)) (Finset.mem_univ i)
    _ ≤ _ := hx.2.1 θ ht v hv
  have hu : dot θ (x θ) ≤ θ i * ∑ l, x θ l := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    by_cases h : l ∈ B
    · exact mul_le_mul_of_nonneg_right (hmax l h) (hx.1 _ ht l)
    · simp [hoff l h]
  have hh := (mul_le_mul_iff_right₀ hiθ).mp (hl.trans hu)
  apply (mul_le_mul_of_nonneg_right hh he0.le).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (he l (Finset.mem_univ _)) (hx.1 _ ht l)

private lemma switch_mass {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s : Pt N) (j : Fin N) (hj : s j = 0) (q : ℝ) (hq : 0 < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, IsFeasible1 (GP.G r) s x →
      δ ≤ (GP.G r).real {θ | dot θ (x θ) < q*θ j} := by
  classical
  letI := hGP.2.2.2.2.2.1 r
  obtain ⟨M,hM,hbound⟩ := uniform_bound GP hGP r s
  let a := M/(M+q)
  have ha : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let A := {θ : Pt N | a < θ j}
  refine ⟨(GP.G r).real A, ENNReal.toReal_pos (cap_pos GP hGP r j a ha).ne' (measure_ne_top _ _),?_⟩
  intro x hx
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [groups_ae GP r,unused GP r s x hx j hj] with θ ht hz hθ
  have H : dot θ (x θ) ≤ (1-θ j)*M := by
    have hsum := Finset.sum_erase_add Finset.univ (fun l => θ l) (Finset.mem_univ j)
    rw [ht.2] at hsum
    unfold dot
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),hz,mul_zero,add_zero,← (eq_sub_of_add_eq hsum),Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound x hx θ ht i) (ht.1 i)
  apply H.trans_lt
  have := (div_lt_iff₀ (show 0 < M+q by positivity)).mp hθ
  linarith

private lemma option_gain {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s : Pt N) (j : Fin N) (q : ℝ) (hq : 0 < q)
    (x : Pt N → Pt N) (hx : IsFeasible1 (GP.G r) s x)
    (hclear : ∀ i, ∫ θ, x θ i ∂(GP.G r) = s i) (b : ℝ)
    (hl : ∀ᵐ θ ∂(GP.G r), b ≤ ∑ i, x θ i * etaGroup GP r i) :
    let m := (GP.G r).real {θ | dot θ (x θ) < q*θ j}
    objective1 (GP.G r) (GP.lam r) x + m*b ≤
      value1 (GP.G r) (GP.lam r) (s+(m*q) • basisVec j) := by
  classical
  letI := hGP.2.2.2.2.2.1 r
  let G := GP.G r
  let D := {θ : Pt N | dot θ (x θ) < q*θ j}
  let m := G.real D
  let o := q • basisVec j
  have dot_o (θ : Pt N) : dot θ o = q*θ j := by simp [dot,o,basisVec,mk,mul_ite,mul_comm]
  have hn_o (i : Fin N) : 0 ≤ o i := by simp [o,basisVec,mk,mul_ite]; split <;> positivity
  have hD : NullMeasurableSet D G := by
    apply nullMeasurableSet_lt _ (by fun_prop)
    unfold dot
    apply Finset.aemeasurable_fun_sum
    intro i _
    exact (by fun_prop : AEMeasurable (fun θ : Pt N => θ i) G).mul (hx.2.2 i).1.aemeasurable
  let y := fun θ => if θ ∈ D then o else x θ
  let z : Pt N := mk (fun i => ∫ θ, D.indicator (fun θ => x θ i) θ ∂G)
  have zpos (i) : 0 ≤ z i := by
    apply integral_nonneg_of_ae
    filter_upwards [groups_ae GP r] with θ ht
    by_cases h : θ ∈ D <;> simp [h,Set.indicator,hx.1 _ ht i]
  have hf (i) : Integrable (fun θ => D.indicator (fun θ => x θ i) θ) G := (hx.2.2 i).1.indicator₀ hD
  have hc (i) : Integrable (D.indicator (fun _ => o i)) G := (integrable_const _).indicator₀ hD
  have yid (i) : (fun θ => y θ i) =
      (fun θ => (x θ i - D.indicator (fun v => x v i) θ) + D.indicator (fun _ => o i) θ) := by
    funext θ; by_cases h : θ ∈ D <;> simp [y,h,Set.indicator]
  have yi (i) : Integrable (fun θ => y θ i) G := by
    rw [yid]; exact ((hx.2.2 i).1.sub (hf i)).add (hc i)
  have old (θ) : dot θ (x θ) ≤ dot θ (y θ) := by
    by_cases h : θ ∈ D
    · simpa [y,h,dot_o] using (le_of_lt h : dot θ (x θ) ≤ q*θ j)
    · simp [y,h]
  have opt (θ) : dot θ o ≤ dot θ (y θ) := by
    by_cases h : θ ∈ D
    · simp [y,h]
    · simpa [y,h,dot_o] using (le_of_not_gt h : q*θ j ≤ dot θ (x θ))
  have hrule : IsFeasible1 G (s+(m*q) • basisVec j) (fun θ => y θ+z) := by
    refine ⟨?_,?_,?_⟩
    · intro θ ht i
      apply add_nonneg _ (zpos i)
      by_cases h : θ ∈ D <;> simp [y,h,hn_o,hx.1 _ ht i]
    · intro θ ht τ hτ
      simp only [dot_add,add_le_add_iff_right]
      by_cases h : τ ∈ D
      · simpa only [y,if_pos h] using opt θ
      · change dot θ (y τ) ≤ _
        rw [show y τ = x τ by simp [y,h]]
        exact (hx.2.1 _ ht _ hτ).trans (old θ)
    · intro i
      refine ⟨(yi i).add (integrable_const (z i)),?_⟩
      change (∫ θ, y θ i + z i ∂G) ≤ s i + (m*q)*basisVec j i
      rw [integral_add (yi i) (integrable_const _),integral_const]
      simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      have hxint : Integrable (fun θ => x θ i) G := (hx.2.2 i).1
      have hdiff : Integrable (fun θ => x θ i - D.indicator (fun v => x v i) θ) G := hxint.sub (hf i)
      rw [yid,integral_add hdiff (hc i),integral_sub hxint (hf i),integral_indicator₀ (f := fun _ => o i) hD,setIntegral_const]
      change (∫ θ, x θ i ∂(GP.G r)) - z i + m * (q * basisVec j i) + z i ≤ _
      rw [hclear]; linarith
  have hbase : objective1 G (GP.lam r) x ≤ objective1 G (GP.lam r) y := by
    apply integral_mono_ae (objective_int GP hGP r x (fun i => (hx.2.2 i).1)) (objective_int GP hGP r y yi)
    filter_upwards [groups_ae GP r] with θ ht
    exact mul_le_mul_of_nonneg_left (old θ) ((hGP.2.2.2.2.2.2.1 r).2.1 θ ht)
  have hzval : m*b ≤ ∑ i, z i * etaGroup GP r i := by
    have H : ∀ᵐ θ ∂G, D.indicator (fun _ => b) θ ≤ ∑ i, D.indicator (fun v => x v i) θ * etaGroup GP r i := by
      filter_upwards [hl] with θ h
      by_cases ht : θ ∈ D <;> simp [ht,Set.indicator,h]
    have hh := integral_mono_ae ((integrable_const b).indicator₀ hD)
      (integrable_finsetSum _ (fun i _ => (hf i).mul_const (etaGroup GP r i))) H
    rw [integral_indicator₀ hD,setIntegral_const,integral_finsetSum _ (fun i _ => (hf i).mul_const _)] at hh
    simpa [m,z,mk,integral_mul_const,smul_eq_mul] using hh
  apply le_trans _ (le_csSup (bounded_welfares GP hGP r _) ⟨_,hrule,rfl⟩)
  rw [objective_translate GP hGP r y yi z]
  exact add_le_add hbase hzval

theorem solution {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (r : Fin R)
    (s : Pt N) (hs : ∀ i, 0 ≤ s i) (j k : Fin N) (hj : s j = 0) (hk : 0 < s k) :
    ∀ L : ℝ, ∃ t : ℝ, 0 < t ∧ groupValue GP r s + L * t < groupValue GP r (s + t • basisVec j) := by
  intro L
  have hp := hGP.2.2.1 r
  let cap := (GP.pi r)⁻¹ • s
  have hn (i) : 0 ≤ cap i := mul_nonneg (inv_nonneg.mpr hp.le) (hs i)
  have hzero : cap j = 0 := by simp [cap,hj]
  have hpos : 0 < cap k := mul_pos (inv_pos.mpr hp) hk
  obtain ⟨b,hb,hl⟩ := freed_lower GP hGP r cap hn k hpos
  let q := b/(|L|+1)
  have hq : 0 < q := div_pos hb (by positivity)
  have hgap : 0 < b-L*q := by
    have hq' : q*(|L|+1) = b := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self L) hq.le]
  obtain ⟨δ,hδ,hmass⟩ := switch_mass GP hGP r cap j hzero q hq
  obtain ⟨x,hx,hclear,hnear⟩ := near_saturated GP hGP r cap hn (ε := δ*(b-L*q)/2) (by positivity)
  let m := (GP.G r).real {θ | dot θ (x θ) < q*θ j}
  have hm : δ ≤ m := hmass x hx
  have hw := option_gain GP hGP r cap j q hq x hx hclear b (hl x hx hclear)
  change objective1 _ _ x + m*b ≤ value1 _ _ (cap+(m*q) • basisVec j) at hw
  have himp : value1 (GP.G r) (GP.lam r) cap + L*(m*q) < value1 (GP.G r) (GP.lam r) (cap+(m*q) • basisVec j) := by
    nlinarith [mul_le_mul_of_nonneg_right hm hgap.le,mul_pos hδ hgap]
  refine ⟨GP.pi r * (m*q),mul_pos hp (mul_pos (hδ.trans_le hm) hq),?_⟩
  unfold groupValue
  have heq : (GP.pi r)⁻¹ • (s + (GP.pi r * (m*q)) • basisVec j) = cap + (m*q) • basisVec j := by
    rw [smul_add,smul_smul,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  rw [heq]
  have H := mul_lt_mul_of_pos_left himp hp
  dsimp only [cap] at H ⊢
  linarith
