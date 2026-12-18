-- Prove2me | solution 1 for SelDisclosure.claim_24
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:34:04.390587+00:00
-- url     : https://prove2.me/submissions/c80c10f9-9dbb-443e-bb09-27f42535875b

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_55.hex_13.Def_SelDisclosure_IsICMechanism

open MeasureTheory ProbabilityTheory Filter Topology
open SelDisclosure

section Helpers24

private lemma measurableSet_Icc_upward {I : Set ℝ} (hsub : I ⊆ Set.Icc (0 : ℝ) 1)
    (hup : ∀ x ∈ I, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → y ∈ I) : MeasurableSet I := by
  by_cases hne : I.Nonempty
  · let a := sInf I
    have ha0 : 0 ≤ a := le_csInf hne fun x hx => (hsub hx).1
    have hb : BddBelow I := ⟨0, fun x hx => (hsub hx).1⟩
    by_cases ha_mem : a ∈ I
    · have heq : I = Set.Icc a 1 := by
        ext x; constructor
        · intro hx; exact ⟨csInf_le hb hx, (hsub hx).2⟩
        · intro ⟨hax, hx1⟩; exact hup a ha_mem x ⟨ha0.trans hax, hx1⟩ hax
      rw [heq]; exact measurableSet_Icc
    · have heq : I = Set.Ioc a 1 := by
        ext x; constructor
        · intro hx
          refine ⟨lt_of_le_of_ne (csInf_le hb hx) ?_, (hsub hx).2⟩
          intro hxa; apply ha_mem; subst hxa; exact hx
        · intro ⟨hax, hx1⟩
          obtain ⟨y, hyI, hyx⟩ := (csInf_lt_iff hb hne).mp hax
          exact hup y hyI x ⟨(hsub hyI).1.trans hyx.le, hx1⟩ hyx.le
      rw [heq]; exact measurableSet_Ioc
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact MeasurableSet.empty

private lemma canSend_dataset_mono {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (h12 : μ₁ ≤ μ₂) (j : Fin J) :
    CanSend (dataset G (μ₂, j)) (dataset G (μ₁, j)) := by
  refine ⟨fun d => mul_nonneg hμ₁ (G.f_nonneg j d), fun d => ?_⟩
  exact mul_le_mul_of_nonneg_right h12 (G.f_nonneg j d)

private lemma canSend_trans {D : Type*} {x y z : D → ℝ}
    (hxy : CanSend x y) (hyz : CanSend y z) : CanSend x z :=
  ⟨hyz.1, hyz.2.trans hxy.2⟩

private lemma dataset_nonneg {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    {μ : ℝ} (hμ : 0 ≤ μ) (j : Fin J) : 0 ≤ dataset G (μ, j) :=
  fun d => mul_nonneg hμ (G.f_nonneg j d)

private lemma postMean_bddAbove {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (hbel : ∀ m, IsBeliefVec (β m)) (x : D → ℝ) :
    BddAbove (postMean G β '' {m | CanSend x m}) := by
  refine ⟨∑ j : Fin J, |G.θ j|, ?_⟩
  rintro _ ⟨m, _, rfl⟩
  rw [postMean]
  calc ∑ j, β m j * G.θ j
      ≤ ∑ j, |β m j * G.θ j| := Finset.sum_le_sum fun j _ => le_abs_self _
    _ = ∑ j, β m j * |G.θ j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg ((hbel m).1 j)]
    _ ≤ ∑ j, 1 * |G.θ j| := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc β m j ≤ ∑ i, β m i := Finset.single_le_sum (fun i _ => (hbel m).1 i) (Finset.mem_univ j)
          _ = 1 := (hbel m).2
    _ = ∑ j, |G.θ j| := by simp

private lemma postMean_le_outcomeAt {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (hbel : ∀ m, IsBeliefVec (β m)) {x m : D → ℝ}
    (hsend : CanSend x m) : postMean G β m ≤ outcomeAt G β x :=
  le_csSup (postMean_bddAbove G β hbel x) ⟨m, hsend, rfl⟩

private lemma outcomeAt_mono_canSend {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (β : (D → ℝ) → Fin J → ℝ) (hbel : ∀ m, IsBeliefVec (β m)) {x y : D → ℝ}
    (hx : 0 ≤ x) (hxy : CanSend y x) : outcomeAt G β x ≤ outcomeAt G β y := by
  refine csSup_le_csSup (postMean_bddAbove G β hbel y) ⟨_, 0, ⟨le_rfl, hx⟩, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, canSend_trans hxy hm, rfl⟩

private lemma measurableSet_upperSet {J : ℕ} {D : Type*} [Fintype D]
    (G : Game J D) (S : Set (D → ℝ)) : MeasurableSet (upperSet G S) := by
  have heq : upperSet G S = ⋃ j : Fin J,
      {μ ∈ Set.Icc (0 : ℝ) 1 | ∃ m ∈ S, CanSend (dataset G (μ, j)) m} ×ˢ ({j} : Set (Fin J)) := by
    ext ⟨μ, j⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hμ, m, hmS, hsend⟩
      exact ⟨j, ⟨hμ, m, hmS, hsend⟩, rfl⟩
    · rintro ⟨k, ⟨hμ, m, hmS, hsend⟩, rfl⟩
      exact ⟨hμ, m, hmS, hsend⟩
  rw [heq]
  refine MeasurableSet.iUnion fun j => MeasurableSet.prod ?_ (measurableSet_singleton j)
  refine measurableSet_Icc_upward (I := {μ ∈ Set.Icc (0 : ℝ) 1 | ∃ m ∈ S, CanSend (dataset G (μ, j)) m})
    (fun μ hμ => hμ.1) ?_
  rintro μ₁ ⟨hμ₁, m, hmS, hsend⟩ μ₂ hμ₂ h12
  exact ⟨hμ₂, m, hmS, canSend_trans (canSend_dataset_mono G hμ₁.1 h12 j) hsend⟩

private lemma typeLaw_isFinite {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) :
    IsFiniteMeasure (typeLaw G) := by
  constructor
  rw [typeLaw]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin J, ENNReal.ofReal (G.prior j) *
      ((volume.withDensity (fun μ => ENNReal.ofReal (G.g j μ))).map (fun μ : ℝ => (μ, j))) Set.univ =
      ENNReal.ofReal (G.prior j) := by
    intro j
    have hm : Measurable (fun μ : ℝ => (μ, j)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (G.g_integrable j) (ae_of_all _ (G.g_nonneg j)),
      G.g_total j, ENNReal.ofReal_one, mul_one]
  simp_rw [hterm]
  exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top

private lemma typeLaw_ae_Icc {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) :
    ∀ᵐ t ∂(typeLaw G), t.1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff, typeLaw]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero_iff.mpr fun j _ => ?_
  have hm_eq : (volume.withDensity (fun μ => ENNReal.ofReal (G.g j μ))).map (fun μ : ℝ => (μ, j))
      {a : ℝ × Fin J | a.1 ∉ Set.Icc 0 1} = 0 := by
    have hm : Measurable (fun μ : ℝ => (μ, j)) := measurable_id.prodMk measurable_const
    have hs : MeasurableSet {a : ℝ × Fin J | a.1 ∉ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.compl.preimage measurable_fst
    rw [Measure.map_apply hm hs, withDensity_apply _ (hs.preimage hm)]
    have hcongr : Set.EqOn (fun μ => ENNReal.ofReal (G.g j μ)) (fun _ => 0)
        ((fun μ : ℝ => (μ, j)) ⁻¹' {a | a.1 ∉ Set.Icc 0 1}) := by
      intro μ hμ
      rw [Set.mem_preimage] at hμ
      dsimp only
      rw [G.g_support j μ hμ, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun (hs.preimage hm) hcongr]
    simp
  rw [hm_eq, mul_zero]

private lemma msgLaw_isFinite {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) [IsMarkovKernel σ] :
    IsFiniteMeasure (msgLaw G σ) := by
  have := typeLaw_isFinite G
  constructor
  rw [msgLaw, Measure.map_apply measurable_snd MeasurableSet.univ, jointLaw,
    Measure.compProd_apply (MeasurableSet.univ.preimage measurable_snd)]
  have hcongr : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' (Prod.snd ⁻¹' Set.univ))) = fun _ => 1 := by
    ext t; simp
  rw [hcongr, lintegral_one]
  exact measure_lt_top (typeLaw G) Set.univ

private lemma measurableSet_dataset_image {J : ℕ} {D : Type*} [Fintype D]
    (G : Game J D) (j : Fin J) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet ((fun μ : ℝ => dataset G (μ, j)) '' s) := by
  let ψ : (D → ℝ) → ℝ := fun m => ∑ d, m d
  have hψ_meas : Measurable ψ := Finset.measurable_sum _ fun d _ => measurable_pi_apply d
  have hφ_meas : Measurable (fun μ : ℝ => dataset G (μ, j)) :=
    measurable_pi_lambda _ fun d => measurable_id.mul_const (G.f j d)
  have hleft : ∀ μ : ℝ, ψ (dataset G (μ, j)) = μ := by
    intro μ
    simp [ψ, dataset, ← Finset.mul_sum, G.f_sum j]
  have heq : ((fun μ : ℝ => dataset G (μ, j)) '' s) =
      {m : D → ℝ | ψ m ∈ s ∧ dataset G (ψ m, j) = m} := by
    ext m
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      simp only [Set.mem_ofPred_eq]
      rw [hleft μ]
      exact ⟨hμ, rfl⟩
    · rintro ⟨hm, heq⟩
      exact ⟨ψ m, hm, heq⟩
  rw [heq]
  exact (hs.preimage hψ_meas).inter (measurableSet_eq_fun (hφ_meas.comp hψ_meas) measurable_id)

private lemma measurableSet_completeDatasets {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) :
    MeasurableSet (completeDatasets G) := by
  have heq : completeDatasets G = ⋃ k : Fin J, (fun μ : ℝ => dataset G (μ, k)) '' Set.Icc (0 : ℝ) 1 := by
    ext m
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨μ, hμ, k, rfl⟩; exact ⟨k, μ, hμ, rfl⟩
    · rintro ⟨k, μ, hμ, rfl⟩; exact ⟨μ, hμ, k, rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k => measurableSet_dataset_image G k measurableSet_Icc

private lemma measurableSet_canSend {D : Type*} [Fintype D] (x : D → ℝ) :
    MeasurableSet {m : D → ℝ | CanSend m x} := by
  have heq : {m : D → ℝ | CanSend m x} = ⋂ d : D, {m : D → ℝ | 0 ≤ x d ∧ x d ≤ m d} := by
    ext m
    simp only [CanSend, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h d; exact ⟨h.1 d, h.2 d⟩
    · intro h; exact ⟨fun d => (h d).1, fun d => (h d).2⟩
  rw [heq]
  refine MeasurableSet.iInter fun d => ?_
  by_cases h0 : 0 ≤ x d
  · have : {m : D → ℝ | 0 ≤ x d ∧ x d ≤ m d} = {m : D → ℝ | x d ≤ m d} := by
      ext m; simp [h0]
    rw [this]
    exact measurableSet_le measurable_const (measurable_pi_apply d)
  · have : {m : D → ℝ | 0 ≤ x d ∧ x d ≤ m d} = ∅ := by
      ext m; simp [h0]
    rw [this]
    exact MeasurableSet.empty

private lemma measurableSet_upward_canSend_image {J : ℕ} {D : Type*} [Fintype D]
    (G : Game J D) (a : ℝ × Fin J → ℝ) (ha : IsICMechanism G a) (v : ℝ) :
    MeasurableSet {m : D → ℝ | ∃ m₀ ∈ (fun t => dataset G t) '' {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ a t}, CanSend m m₀} := by
  have heq : {m : D → ℝ | ∃ m₀ ∈ (fun t => dataset G t) '' {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ a t}, CanSend m m₀} =
      ⋃ k : Fin J, {m : D → ℝ | ∃ μ ∈ {μ : ℝ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ a (μ, k)},
        CanSend m (dataset G (μ, k))} := by
    ext m
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m₀, ⟨⟨μ, k⟩, ⟨hμ, hva⟩, rfl⟩, hsend⟩
      exact ⟨k, μ, ⟨hμ, hva⟩, hsend⟩
    · rintro ⟨k, μ, ⟨hμ, hva⟩, hsend⟩
      exact ⟨dataset G (μ, k), ⟨(μ, k), ⟨hμ, hva⟩, rfl⟩, hsend⟩
  rw [heq]
  refine MeasurableSet.iUnion fun k => ?_
  let I : Set ℝ := {μ : ℝ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ a (μ, k)}
  have hup : ∀ x ∈ I, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → y ∈ I := by
    intro x hx y hy hxy
    exact ⟨hy, hx.2.trans (ha (x, k) (y, k) hx.1 hy (canSend_dataset_mono G hx.1.1 hxy k))⟩
  by_cases hne : I.Nonempty
  · let c := sInf I
    have hc0 : 0 ≤ c := le_csInf hne fun x hx => hx.1.1
    have hbd : BddBelow I := ⟨0, fun x hx => hx.1.1⟩
    by_cases hc_mem : c ∈ I
    · have hset : {m : D → ℝ | ∃ μ ∈ I, CanSend m (dataset G (μ, k))} =
          {m : D → ℝ | CanSend m (dataset G (c, k))} := by
        ext m; constructor
        · rintro ⟨μ, hμ, hsend⟩
          exact canSend_trans hsend (canSend_dataset_mono G hc_mem.1.1 (csInf_le hbd hμ) k)
        · intro hsend
          exact ⟨c, hc_mem, hsend⟩
      rw [hset]
      exact measurableSet_canSend (dataset G (c, k))
    · have hIoc : I = Set.Ioc c 1 := by
        ext x; constructor
        · intro hx
          refine ⟨lt_of_le_of_ne (csInf_le hbd hx) ?_, hx.1.2⟩
          intro hxc; apply hc_mem; subst hxc; exact hx
        · intro ⟨hcx, hx1⟩
          obtain ⟨y, hyI, hyx⟩ := (csInf_lt_iff hbd hne).mp hcx
          exact hup y hyI x ⟨hyI.1.1.trans hyx.le, hx1⟩ hyx.le
      have hc1 : c < 1 := by
        obtain ⟨x, hx⟩ := hne
        rw [hIoc] at hx
        exact hx.1.trans_le hx.2
      have hset : {m : D → ℝ | ∃ μ ∈ I, CanSend m (dataset G (μ, k))} =
          ⋃ n : ℕ, {m : D → ℝ | CanSend m (dataset G (min 1 (c + 1 / ((n : ℝ) + 1)), k))} := by
        ext m
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨μ, hμ, hsend⟩
          rw [hIoc] at hμ
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hμ.1)
          have hμ' : min 1 (c + 1 / ((n : ℝ) + 1)) ≤ μ :=
            (min_le_right _ _).trans (by linarith)
          have hnonneg : 0 ≤ min 1 (c + 1 / ((n : ℝ) + 1)) :=
            le_min zero_le_one (add_nonneg hc0 (by positivity))
          exact ⟨n, canSend_trans hsend (canSend_dataset_mono G hnonneg hμ' k)⟩
        · rintro ⟨n, hsend⟩
          refine ⟨min 1 (c + 1 / ((n : ℝ) + 1)), ?_, hsend⟩
          rw [hIoc]
          exact ⟨lt_min hc1 (lt_add_of_pos_right c (by positivity)), min_le_left _ _⟩
      rw [hset]
      exact MeasurableSet.iUnion fun n => measurableSet_canSend _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hset : {m : D → ℝ | ∃ μ ∈ I, CanSend m (dataset G (μ, k))} = ∅ := by
      ext m; simp [hne]
    rw [hset]
    exact MeasurableSet.empty

private lemma typeLaw_measure_sum_slices {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    {T : Set (ℝ × Fin J)} (hT : MeasurableSet T) :
    ∑ j : Fin J, typeLaw G (T ∩ {t : ℝ × Fin J | t.2 = j}) = typeLaw G T := by
  have hpart : (⋃ j : Fin J, (T ∩ {t : ℝ × Fin J | t.2 = j})) = T := by
    ext ⟨μ, j⟩; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin J => T ∩ {t : ℝ × Fin J | t.2 = j}) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨μ, k⟩ ⟨_, rfl⟩ ⟨_, hk⟩
    exact hij hk
  have hmu := measure_iUnion (μ := typeLaw G) hdisj
    (fun j => hT.inter (measurableSet_eq.preimage measurable_snd))
  rw [hpart, tsum_fintype] at hmu
  exact hmu.symm

private lemma jointLaw_slice_inter {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) [IsMarkovKernel σ]
    {T : Set (ℝ × Fin J)} (hT : MeasurableSet T) (j : Fin J)
    {A : Set (D → ℝ)} (hA : MeasurableSet A) :
    jointLaw G σ {p | p.1 ∈ T ∧ p.1.2 = j ∧ p.2 ∈ A} =
      ∫⁻ t in (T ∩ {t : ℝ × Fin J | t.2 = j}), σ t A ∂(typeLaw G) := by
  classical
  have := typeLaw_isFinite G
  have hmeas : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T ∧ p.1.2 = j ∧ p.2 ∈ A} :=
    (hT.preimage measurable_fst).inter
      (((measurableSet_eq.preimage measurable_snd).preimage measurable_fst).inter (hA.preimage measurable_snd))
  rw [jointLaw, Measure.compProd_apply hmeas]
  have hsj : MeasurableSet (T ∩ {t : ℝ × Fin J | t.2 = j}) :=
    hT.inter (measurableSet_eq.preimage measurable_snd)
  have hcongr : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' {p | p.1 ∈ T ∧ p.1.2 = j ∧ p.2 ∈ A})) =
      Set.indicator (T ∩ {t : ℝ × Fin J | t.2 = j}) (fun t => σ t A) := by
    ext t
    rw [Set.indicator_apply]
    by_cases ht : t ∈ T ∩ {t : ℝ × Fin J | t.2 = j}
    · simp only [ht, ↓reduceIte]
      have ht1 : t ∈ T := ht.1
      have ht2 : t.2 = j := ht.2
      congr 1; ext m; simp [ht1, ht2]
    · simp only [ht, ↓reduceIte]
      have hpre : Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T ∧ p.1.2 = j ∧ p.2 ∈ A} = ∅ := by
        ext m; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
        rintro ⟨h1, h2, _⟩
        exact ht ⟨h1, h2⟩
      rw [hpre, measure_empty]
  rw [hcongr, lintegral_indicator hsj]

private lemma deriv_nonneg_of_strictMonoOn {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {c : ℝ} (hmono : StrictMonoOn f (Set.Iic c)) : ∀ x ≤ c, 0 ≤ deriv f x := by
  intro x hxc
  have ht : Tendsto (slope f x) (nhdsWithin x (Set.Iio x)) (nhds (deriv f x)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope).mp ((hf x).hasDerivAt.hasDerivWithinAt (s := Set.Iio x))
    rwa [Set.sdiff_singleton_eq_self Set.self_notMem_Iio] at h1
  have hnb : (nhdsWithin x (Set.Iio x)).NeBot := nhdsWithin_Iio_neBot (le_refl x)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyx : y < x := hy
  rw [slope_def_field]
  have hinv : (y - x)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hyx.le)
  have hsub : f y - f x ≤ 0 := sub_nonpos.mpr (hmono.monotoneOn (hyx.le.trans hxc) hxc hyx.le)
  exact mul_nonneg_of_nonpos_of_nonpos hsub hinv

private lemma deriv_nonpos_of_strictAntiOn {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {c : ℝ} (hanti : StrictAntiOn f (Set.Ici c)) : ∀ x ≥ c, deriv f x ≤ 0 := by
  intro x hxc
  have ht : Tendsto (slope f x) (nhdsWithin x (Set.Ioi x)) (nhds (deriv f x)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope).mp ((hf x).hasDerivAt.hasDerivWithinAt (s := Set.Ioi x))
    rwa [Set.sdiff_singleton_eq_self Set.self_notMem_Ioi] at h1
  have hnb : (nhdsWithin x (Set.Ioi x)).NeBot := nhdsWithin_Ioi_neBot (le_refl x)
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hxy : x < y := hy
  rw [slope_def_field]
  have hinv : 0 ≤ (y - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hxy.le)
  have hsub : f y - f x ≤ 0 := sub_nonpos.mpr (hanti.antitoneOn hxc (hxc.trans hxy.le) hxy.le)
  exact div_nonpos_of_nonpos_of_nonneg hsub (sub_nonneg.mpr hxy.le)

private lemma du_integrableOn {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (c a b : ℝ) (_hab : a ≤ b)
    (hnonneg : ∀ x ≤ c, 0 ≤ deriv f x) (hnonpos : ∀ x ≥ c, deriv f x ≤ 0) :
    IntegrableOn (deriv f) (Set.Ioc a b) volume := by
  by_cases hbc : b ≤ c
  · exact intervalIntegral.integrableOn_deriv_of_nonneg hf.continuous.continuousOn
      (fun x _ => (hf x).hasDerivAt) (fun x hx => hnonneg x (hx.2.le.trans hbc))
  · by_cases hca : c ≤ a
    · have hneg : IntegrableOn (fun x => -deriv f x) (Set.Ioc a b) volume :=
        intervalIntegral.integrableOn_deriv_of_nonneg (hf.continuous.neg.continuousOn)
          (fun x _ => ((hf x).hasDerivAt).neg) (fun x hx => neg_nonneg.mpr (hnonpos x (hca.trans hx.1.le)))
      simpa using hneg.neg
    · have hac : a < c := not_le.mp hca
      have hcb : c < b := not_le.mp hbc
      have h1 : IntegrableOn (deriv f) (Set.Ioc a c) volume :=
        intervalIntegral.integrableOn_deriv_of_nonneg hf.continuous.continuousOn
          (fun x _ => (hf x).hasDerivAt) (fun x hx => hnonneg x hx.2.le)
      have h2 : IntegrableOn (fun x => -deriv f x) (Set.Ioc c b) volume :=
        intervalIntegral.integrableOn_deriv_of_nonneg (hf.continuous.neg.continuousOn)
          (fun x _ => ((hf x).hasDerivAt).neg) (fun x hx => neg_nonneg.mpr (hnonpos x hx.1.le))
      have h2' : IntegrableOn (deriv f) (Set.Ioc c b) volume := by simpa using h2.neg
      rw [← Set.Ioc_union_Ioc_eq_Ioc hac.le hcb.le]
      exact h1.union h2'

private lemma bayes_zero_setIntegral {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ)
    (hmk : IsMarkovKernel σ) (hbel : ∀ m, IsBeliefVec (β m)) (hbc : BayesConsistent G σ β)
    {A : Set (D → ℝ)} (hA : MeasurableSet A) :
    ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ A}, (G.θ p.1.2 - postMean G β p.2) ∂(jointLaw G σ) = 0 := by
  have := typeLaw_isFinite G
  have := msgLaw_isFinite G σ
  have hjoint_fin : IsFiniteMeasure (jointLaw G σ) := by
    constructor
    rw [jointLaw, Measure.compProd_apply MeasurableSet.univ]
    have h1 : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' Set.univ)) = fun _ => 1 := by
      ext t; simp
    rw [h1, lintegral_one]
    exact measure_lt_top (typeLaw G) Set.univ
  have hθ_int : IntegrableOn (fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2)
      {p | p.2 ∈ A} (jointLaw G σ) := by
    refine Integrable.of_bound ?_ (∑ j : Fin J, |G.θ j|) ?_
    · exact (Measurable.of_discrete.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        simpa using Finset.single_le_sum (fun j _ => abs_nonneg (G.θ j)) (Finset.mem_univ p.1.2)
  have hpm_meas : Measurable (postMean G β) :=
    Finset.measurable_sum _ fun j _ => (hbc.1 j).mul_const (G.θ j)
  have hpm_int : IntegrableOn (fun p : (ℝ × Fin J) × (D → ℝ) => postMean G β p.2)
      {p | p.2 ∈ A} (jointLaw G σ) := by
    refine Integrable.of_bound ?_ (∑ j : Fin J, |G.θ j|) ?_
    · exact (hpm_meas.comp measurable_snd).aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs, postMean]
      calc |∑ j, β p.2 j * G.θ j|
          ≤ ∑ j, |β p.2 j * G.θ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, β p.2 j * |G.θ j| := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_of_nonneg ((hbel p.2).1 j)]
        _ ≤ ∑ j, 1 * |G.θ j| := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            ((Finset.single_le_sum (fun i _ => (hbel p.2).1 i) (Finset.mem_univ j)).trans (hbel p.2).2.le)
            (abs_nonneg _)
        _ = ∑ j, |G.θ j| := by simp
  have hlhs : ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ A}, G.θ p.1.2 ∂(jointLaw G σ) =
      ∑ j : Fin J, G.θ j * (jointLaw G σ {p | p.1.2 = j ∧ p.2 ∈ A}).toReal := by
    have hfn : (fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2) =
        fun p => ∑ j : Fin J, Set.indicator {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} (fun _ => G.θ j) p := by
      ext p
      rw [Finset.sum_eq_single p.1.2]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ p.1.2) h
    have hint_j : ∀ j : Fin J, IntegrableOn
        (Set.indicator {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} (fun _ => G.θ j))
        {p | p.2 ∈ A} (jointLaw G σ) := by
      intro j
      have hj_meas : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} :=
        (measurableSet_eq.preimage measurable_snd).preimage measurable_fst
      exact ((integrableOn_const (hs := measure_ne_top _ _)).indicator hj_meas)
    calc ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ A}, G.θ p.1.2 ∂(jointLaw G σ)
        = ∫ p in {p | p.2 ∈ A},
            (∑ j : Fin J, Set.indicator {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} (fun _ => G.θ j) p)
            ∂(jointLaw G σ) := by rw [hfn]
      _ = ∑ j : Fin J, ∫ p in {p | p.2 ∈ A},
            Set.indicator {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} (fun _ => G.θ j) p
            ∂(jointLaw G σ) := integral_finsetSum _ fun j _ => hint_j j
      _ = ∑ j : Fin J, G.θ j * (jointLaw G σ {p | p.1.2 = j ∧ p.2 ∈ A}).toReal := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj_meas : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} :=
            (measurableSet_eq.preimage measurable_snd).preimage measurable_fst
          rw [setIntegral_indicator hj_meas]
          have hinter : {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ A} ∩ {p | p.1.2 = j} =
              {p | p.1.2 = j ∧ p.2 ∈ A} := by
            ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
          rw [hinter, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  have hrhs : ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ A}, postMean G β p.2 ∂(jointLaw G σ) =
      ∑ j : Fin J, G.θ j * (jointLaw G σ {p | p.1.2 = j ∧ p.2 ∈ A}).toReal := by
    have hint_β : ∀ j : Fin J, IntegrableOn (fun p : (ℝ × Fin J) × (D → ℝ) => β p.2 j * G.θ j)
        {p | p.2 ∈ A} (jointLaw G σ) := by
      intro j
      refine Integrable.of_bound ?_ |G.θ j| ?_
      · exact (((hbc.1 j).comp measurable_snd).mul_const (G.θ j)).aestronglyMeasurable
      · refine ae_of_all _ fun p => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hbel p.2).1 j)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((Finset.single_le_sum (fun i _ => (hbel p.2).1 i) (Finset.mem_univ j)).trans (hbel p.2).2.le)
    have hpm_sum : (fun p : (ℝ × Fin J) × (D → ℝ) => postMean G β p.2) =
        fun p => ∑ j : Fin J, β p.2 j * G.θ j := funext fun p => rfl
    rw [hpm_sum, integral_finsetSum _ fun j _ => hint_β j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
    have hβ_eq : ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ A}, β p.2 j ∂(jointLaw G σ) =
        (jointLaw G σ {p | p.1.2 = j ∧ p.2 ∈ A}).toReal := by
      rw [hbc.2 j A hA]
      have hmap : ∫ m in A, β m j ∂(msgLaw G σ) =
          ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ A}, β p.2 j ∂(jointLaw G σ) := by
        rw [msgLaw]
        exact setIntegral_map hA ((hbc.1 j).aestronglyMeasurable) measurable_snd.aemeasurable
      rw [← hmap, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun m => (hbel m).1 j) ((hbc.1 j).aestronglyMeasurable)]
    rw [hβ_eq, mul_comm]
  rw [integral_sub hθ_int hpm_int, hlhs, hrhs, sub_self]

private lemma setIntegral_theta_sub_v {J : ℕ} {D : Type*} [Fintype D] (G : Game J D)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (hmk : IsMarkovKernel σ)
    {T : Set (ℝ × Fin J)} (_hT : MeasurableSet T)
    {A : Set (D → ℝ)} (_hA : MeasurableSet A) (v : ℝ) :
    ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T ∧ p.2 ∈ A}, (G.θ p.1.2 - v) ∂(jointLaw G σ) =
      ∑ j : Fin J, (G.θ j - v) * (jointLaw G σ {p | p.1 ∈ T ∧ p.1.2 = j ∧ p.2 ∈ A}).toReal := by
  have := typeLaw_isFinite G
  have hjoint_fin : IsFiniteMeasure (jointLaw G σ) := by
    constructor
    rw [jointLaw, Measure.compProd_apply MeasurableSet.univ]
    have h1 : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' Set.univ)) = fun _ => 1 := by
      ext t; simp
    rw [h1, lintegral_one]
    exact measure_lt_top (typeLaw G) Set.univ
  have hfn : (fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2 - v) =
      fun p => ∑ j : Fin J, Set.indicator {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} (fun _ => G.θ j - v) p := by
    ext p
    rw [Finset.sum_eq_single p.1.2]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ p.1.2) h
  have hint_j : ∀ j : Fin J, IntegrableOn
      (Set.indicator {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} (fun _ => G.θ j - v))
      {p | p.1 ∈ T ∧ p.2 ∈ A} (jointLaw G σ) := by
    intro j
    have hj_meas : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} :=
      (measurableSet_eq.preimage measurable_snd).preimage measurable_fst
    exact ((integrableOn_const (hs := measure_ne_top _ _)).indicator hj_meas)
  rw [hfn, integral_finsetSum _ fun j _ => hint_j j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_meas : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1.2 = j} :=
    (measurableSet_eq.preimage measurable_snd).preimage measurable_fst
  rw [setIntegral_indicator hj_meas]
  have hinter : {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T ∧ p.2 ∈ A} ∩ {p | p.1.2 = j} =
      {p | p.1 ∈ T ∧ p.1.2 = j ∧ p.2 ∈ A} := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hinter, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]

end Helpers24

theorem solution {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β) :
    IsICMechanism G (fun t => outcomeAt G β (dataset G t)) ∧
    ∀ a : ℝ × Fin J → ℝ, IsICMechanism G a →
      mechValue G ur a ≤ mechValue G ur (fun t => outcomeAt G β (dataset G t)) := by
  classical
  have _ := hG
  rcases hσ with ⟨⟨hmk, hbel, hbc, hopt⟩, himit⟩
  have := typeLaw_isFinite G
  have := hmk
  let uStar : ℝ × Fin J → ℝ := fun t => outcomeAt G β (dataset G t)
  have huStar_IC : IsICMechanism G uStar := by
    intro t t' ht _ hsend
    exact outcomeAt_mono_canSend G β hbel (dataset_nonneg G ht.1 t.2) hsend
  refine ⟨huStar_IC, fun a ha => ?_⟩
  -- Nonemptiness of Fin J from prior_sum = 1
  have hJne : (Finset.univ : Finset (Fin J)).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hsum := G.prior_sum
    rw [hem, Finset.sum_empty] at hsum
    linarith
  -- Single-state differentiability and monotonicity of deriv (ur · (G.θ j))
  have hsingle : ∀ j : Fin J,
      Differentiable ℝ (fun x => ur x (G.θ j)) ∧
      StrictMonoOn (fun x => ur x (G.θ j)) (Set.Iic (G.θ j)) ∧
      StrictAntiOn (fun x => ur x (G.θ j)) (Set.Ici (G.θ j)) := by
    intro j
    let p : Fin J → ℝ := Pi.single j 1
    have hp : IsBeliefVec p := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hij : i = j <;> simp [p, hij]
      · simp [p]
    have h := hur p hp
    have hfun : (fun x => ∑ i, p i * ur x (G.θ i)) = fun x => ur x (G.θ j) := by
      ext x; simp [p, Pi.single_apply]
    have hmean : ∑ i, p i * G.θ i = G.θ j := by simp [p, Pi.single_apply]
    rw [hfun, hmean] at h
    exact h
  let du : ℝ → Fin J → ℝ := fun v j => deriv (fun x => ur x (G.θ j)) v
  have hdu_nonneg_θ : ∀ j : Fin J, ∀ x ≤ G.θ j, 0 ≤ du x j := fun j =>
    deriv_nonneg_of_strictMonoOn (hsingle j).1 (hsingle j).2.1
  have hdu_nonpos_θ : ∀ j : Fin J, ∀ x ≥ G.θ j, du x j ≤ 0 := fun j =>
    deriv_nonpos_of_strictAntiOn (hsingle j).1 (hsingle j).2.2
  have hdu_belief_nonpos : ∀ p : Fin J → ℝ, IsBeliefVec p → ∀ v,
      ∑ j, p j * G.θ j ≤ v → ∑ j, p j * du v j ≤ 0 := by
    intro p hp v hle
    have h := hur p hp
    have hder := deriv_nonpos_of_strictAntiOn h.1 h.2.2 v hle
    have hlin : deriv (fun x => ∑ j, p j * ur x (G.θ j)) v = ∑ j, p j * du v j := by
      have hhas : HasDerivAt (fun x => ∑ j, p j * ur x (G.θ j)) (∑ j, p j * du v j) v := by
        convert HasDerivAt.fun_sum fun j _ =>
          ((hsingle j).1 v).hasDerivAt.const_mul (p j) using 1
      exact hhas.deriv
    linarith
  have hdu_belief_nonneg : ∀ p : Fin J → ℝ, IsBeliefVec p → ∀ v,
      v ≤ ∑ j, p j * G.θ j → 0 ≤ ∑ j, p j * du v j := by
    intro p hp v hle
    have h := hur p hp
    have hder := deriv_nonneg_of_strictMonoOn h.1 h.2.1 v hle
    have hlin : deriv (fun x => ∑ j, p j * ur x (G.θ j)) v = ∑ j, p j * du v j := by
      have hhas : HasDerivAt (fun x => ∑ j, p j * ur x (G.θ j)) (∑ j, p j * du v j) v := by
        convert HasDerivAt.fun_sum fun j _ =>
          ((hsingle j).1 v).hasDerivAt.const_mul (p j) using 1
      exact hhas.deriv
    linarith
  -- Compact range [L, R] containing a(t) and uStar(t) for t.1 ∈ [0, 1]
  let L : ℝ := Finset.univ.inf' hJne fun j => min (a (0, j)) (uStar (0, j))
  let R : ℝ := Finset.univ.sup' hJne fun j => max (a (1, j)) (uStar (1, j))
  have ha_bounds : ∀ t : ℝ × Fin J, t.1 ∈ Set.Icc (0 : ℝ) 1 → a t ∈ Set.Icc L R := by
    intro t ht
    constructor
    · refine (Finset.inf'_le (fun j => min (a (0, j)) (uStar (0, j))) (Finset.mem_univ t.2)).trans
        ((min_le_left _ _).trans ?_)
      exact ha (0, t.2) t ⟨le_rfl, zero_le_one⟩ ht (canSend_dataset_mono G le_rfl ht.1 t.2)
    · refine (ha t (1, t.2) ht ⟨zero_le_one, le_rfl⟩ (canSend_dataset_mono G ht.1 ht.2 t.2)).trans
        ((le_max_left _ _).trans
          (Finset.le_sup' (fun j => max (a (1, j)) (uStar (1, j))) (Finset.mem_univ t.2)))
  have hu_bounds : ∀ t : ℝ × Fin J, t.1 ∈ Set.Icc (0 : ℝ) 1 → uStar t ∈ Set.Icc L R := by
    intro t ht
    constructor
    · refine (Finset.inf'_le (fun j => min (a (0, j)) (uStar (0, j))) (Finset.mem_univ t.2)).trans
        ((min_le_right _ _).trans ?_)
      exact huStar_IC (0, t.2) t ⟨le_rfl, zero_le_one⟩ ht (canSend_dataset_mono G le_rfl ht.1 t.2)
    · refine (huStar_IC t (1, t.2) ht ⟨zero_le_one, le_rfl⟩ (canSend_dataset_mono G ht.1 ht.2 t.2)).trans
        ((le_max_right _ _).trans
          (Finset.le_sup' (fun j => max (a (1, j)) (uStar (1, j))) (Finset.mem_univ t.2)))
  have hLR : L ≤ R := by
    obtain ⟨j₀, _⟩ := hJne
    exact (ha_bounds (0, j₀) ⟨le_rfl, zero_le_one⟩).1.trans
      (ha_bounds (0, j₀) ⟨le_rfl, zero_le_one⟩).2
  -- Clamped measurable extensions of a and uStar
  let clamp : ℝ → ℝ := fun μ => max 0 (min 1 μ)
  have hclamp_mem : ∀ μ, clamp μ ∈ Set.Icc (0 : ℝ) 1 := fun μ =>
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 μ)⟩
  have hclamp_eq : ∀ μ ∈ Set.Icc (0 : ℝ) 1, clamp μ = μ := fun μ hμ => by
    simp [clamp, min_eq_right hμ.2, max_eq_right hμ.1]
  have hclamp_mono : Monotone clamp := fun μ₁ μ₂ h =>
    max_le_max_left 0 (min_le_min_left 1 h)
  let aExt : ℝ × Fin J → ℝ := fun t => a (clamp t.1, t.2)
  let uExt : ℝ × Fin J → ℝ := fun t => uStar (clamp t.1, t.2)
  have haExt_meas : Measurable aExt := by
    have hslice : ∀ j : Fin J, Measurable fun μ : ℝ => a (clamp μ, j) := by
      intro j
      refine Monotone.measurable fun μ₁ μ₂ hμ => ?_
      exact ha (clamp μ₁, j) (clamp μ₂, j) (hclamp_mem μ₁) (hclamp_mem μ₂)
        (canSend_dataset_mono G (hclamp_mem μ₁).1 (hclamp_mono hμ) j)
    have hfn : aExt = fun t => ∑ j : Fin J, if t.2 = j then a (clamp t.1, j) else 0 := by
      ext ⟨μ, j⟩; simp [aExt]
    rw [hfn]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ((hslice j).comp measurable_fst) measurable_const
    exact measurableSet_eq.preimage measurable_snd
  have huExt_meas : Measurable uExt := by
    have hslice : ∀ j : Fin J, Measurable fun μ : ℝ => uStar (clamp μ, j) := by
      intro j
      refine Monotone.measurable fun μ₁ μ₂ hμ => ?_
      exact huStar_IC (clamp μ₁, j) (clamp μ₂, j) (hclamp_mem μ₁) (hclamp_mem μ₂)
        (canSend_dataset_mono G (hclamp_mem μ₁).1 (hclamp_mono hμ) j)
    have hfn : uExt = fun t => ∑ j : Fin J, if t.2 = j then uStar (clamp t.1, j) else 0 := by
      ext ⟨μ, j⟩; simp [uExt]
    rw [hfn]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ((hslice j).comp measurable_fst) measurable_const
    exact measurableSet_eq.preimage measurable_snd
  have haExt_bounds : ∀ t, aExt t ∈ Set.Icc L R := fun t => ha_bounds _ (hclamp_mem t.1)
  have huExt_bounds : ∀ t, uExt t ∈ Set.Icc L R := fun t => hu_bounds _ (hclamp_mem t.1)
  have haExt_ae : ∀ᵐ t ∂(typeLaw G), aExt t = a t := by
    filter_upwards [typeLaw_ae_Icc G] with t ht
    change a (clamp t.1, t.2) = a t
    rw [hclamp_eq t.1 ht]
  have huExt_ae : ∀ᵐ t ∂(typeLaw G), uExt t = uStar t := by
    filter_upwards [typeLaw_ae_Icc G] with t ht
    change uStar (clamp t.1, t.2) = uStar t
    rw [hclamp_eq t.1 ht]
  -- Define F(t, v) and verify integrability on (typeLaw G).prod (volume.restrict (Set.Ioc L R))
  let F : ℝ × Fin J → ℝ → ℝ := fun t v =>
    (if uExt t < v ∧ v ≤ aExt t then (1 : ℝ)
     else if aExt t < v ∧ v ≤ uExt t then (-1 : ℝ) else 0) * du v t.2
  have hdu_meas : ∀ j : Fin J, Measurable fun v : ℝ => du v j := fun j =>
    measurable_deriv (fun x => ur x (G.θ j))
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : MeasurableSet {p : (ℝ × Fin J) × ℝ | uExt p.1 < p.2 ∧ p.2 ≤ aExt p.1} :=
      (measurableSet_lt (huExt_meas.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (haExt_meas.comp measurable_fst))
    have h2 : MeasurableSet {p : (ℝ × Fin J) × ℝ | aExt p.1 < p.2 ∧ p.2 ≤ uExt p.1} :=
      (measurableSet_lt (haExt_meas.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (huExt_meas.comp measurable_fst))
    have hcoeff : Measurable fun p : (ℝ × Fin J) × ℝ =>
        if uExt p.1 < p.2 ∧ p.2 ≤ aExt p.1 then (1 : ℝ)
        else if aExt p.1 < p.2 ∧ p.2 ≤ uExt p.1 then (-1 : ℝ) else 0 :=
      Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)
    have hdu_prod : Measurable fun p : (ℝ × Fin J) × ℝ => du p.2 p.1.2 := by
      have hfn : (fun p : (ℝ × Fin J) × ℝ => du p.2 p.1.2) =
          fun p => ∑ j : Fin J, if p.1.2 = j then du p.2 j else 0 := by
        ext p; simp
      rw [hfn]
      refine Finset.measurable_sum _ fun j _ =>
        Measurable.ite ((measurableSet_eq.preimage measurable_snd).preimage measurable_fst)
          ((hdu_meas j).comp measurable_snd) measurable_const
    exact hcoeff.mul hdu_prod
  let ν : Measure ℝ := volume.restrict (Set.Ioc L R)
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hF_int : Integrable (Function.uncurry F) ((typeLaw G).prod ν) := by
    let bound : ℝ → ℝ := fun v => ∑ j : Fin J, |du v j|
    have hbound_int : Integrable bound ν := by
      refine integrable_finsetSum _ fun j _ => ?_
      have hj : Integrable (fun v => du v j) ν :=
        du_integrableOn (hsingle j).1 (G.θ j) L R hLR (hdu_nonneg_θ j) (hdu_nonpos_θ j)
      exact hj.abs
    refine Integrable.mono' (hbound_int.comp_snd (typeLaw G)) hF_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun ⟨t, v⟩ => ?_
    rw [Real.norm_eq_abs, Function.uncurry, abs_mul]
    have hcoeff_abs : |if uExt t < v ∧ v ≤ aExt t then (1 : ℝ)
        else if aExt t < v ∧ v ≤ uExt t then (-1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    calc |if uExt t < v ∧ v ≤ aExt t then (1 : ℝ)
          else if aExt t < v ∧ v ≤ uExt t then (-1 : ℝ) else 0| * |du v t.2|
        ≤ 1 * |du v t.2| := mul_le_mul_of_nonneg_right hcoeff_abs (abs_nonneg _)
      _ = |du v t.2| := one_mul _
      _ ≤ ∑ j : Fin J, |du v j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (du v j)) (Finset.mem_univ t.2)
  -- Pointwise v-integral equals ur(aExt t, θ) - ur(uExt t, θ)
  have hv_int_eq : ∀ t : ℝ × Fin J,
      ∫ v in Set.Ioc L R, F t v = ur (aExt t) (G.θ t.2) - ur (uExt t) (G.θ t.2) := by
    intro t
    have hint_t : IntegrableOn (fun v => du v t.2) (Set.Ioc L R) volume :=
      du_integrableOn (hsingle t.2).1 (G.θ t.2) L R hLR (hdu_nonneg_θ t.2) (hdu_nonpos_θ t.2)
    have hanti : ∀ (x y : ℝ), x ∈ Set.Icc L R → y ∈ Set.Icc L R → x ≤ y →
        ∫ v in Set.Ioc x y, du v t.2 = ur y (G.θ t.2) - ur x (G.θ t.2) := by
      intro x y hx hy hxy
      rw [← intervalIntegral.integral_of_le hxy]
      have hsub : Set.Ioc x y ⊆ Set.Ioc L R := Set.Ioc_subset_Ioc hx.1 hy.2
      have hii : IntervalIntegrable (fun v => du v t.2) volume x y :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hint_t.mono_set hsub)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => ((hsingle t.2).1 v).hasDerivAt) hii
    by_cases hlt : uExt t < aExt t
    · have hcongr : Set.EqOn (F t)
          (Set.indicator (Set.Ioc (uExt t) (aExt t)) (fun v => du v t.2)) (Set.Ioc L R) := by
        intro v _
        dsimp only [F]
        rw [Set.indicator_apply]
        by_cases hv : uExt t < v ∧ v ≤ aExt t
        · have hv_mem : v ∈ Set.Ioc (uExt t) (aExt t) := hv
          simp [hv, hv_mem]
        · have hv_nmem : v ∉ Set.Ioc (uExt t) (aExt t) := hv
          have hv2 : ¬ (aExt t < v ∧ v ≤ uExt t) := fun ⟨h1, h2⟩ => by linarith
          simp [hv, hv2, hv_nmem]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc (huExt_bounds t).1 (haExt_bounds t).2)]
      exact hanti (uExt t) (aExt t) (huExt_bounds t) (haExt_bounds t) hlt.le
    · by_cases hgt : aExt t < uExt t
      · have hcongr : Set.EqOn (F t)
            (Set.indicator (Set.Ioc (aExt t) (uExt t)) (fun v => -du v t.2)) (Set.Ioc L R) := by
          intro v _
          dsimp only [F]
          rw [Set.indicator_apply]
          by_cases hv : aExt t < v ∧ v ≤ uExt t
          · have hv_mem : v ∈ Set.Ioc (aExt t) (uExt t) := hv
            have hv1 : ¬ (uExt t < v ∧ v ≤ aExt t) := fun ⟨h1, h2⟩ => by linarith
            simp [hv, hv1, hv_mem]
          · have hv_nmem : v ∉ Set.Ioc (aExt t) (uExt t) := hv
            have hv1 : ¬ (uExt t < v ∧ v ≤ aExt t) := fun ⟨h1, h2⟩ => by linarith
            simp [hv, hv1, hv_nmem]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
          setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc (haExt_bounds t).1 (huExt_bounds t).2),
          integral_neg, hanti (aExt t) (uExt t) (haExt_bounds t) (huExt_bounds t) hgt.le]
        ring
      · have heq : aExt t = uExt t := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
        have hcongr : Set.EqOn (F t) (fun _ => 0) (Set.Ioc L R) := by
          intro v _
          dsimp only [F]
          rw [heq]
          have h1 : ¬ (uExt t < v ∧ v ≤ uExt t) := fun ⟨h1, h2⟩ => by linarith
          simp [h1]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero, heq, sub_self]
  -- Connect mechValue difference to Fubini double integral
  have ha_int_tl : Integrable (fun t => ur (aExt t) (G.θ t.2)) (typeLaw G) := by
    have hmeas : Measurable (fun t : ℝ × Fin J => ur (aExt t) (G.θ t.2)) := by
      have hfn : (fun t : ℝ × Fin J => ur (aExt t) (G.θ t.2)) =
          fun t => ∑ j : Fin J, if t.2 = j then ur (aExt t) (G.θ j) else 0 := by
        ext t; simp
      rw [hfn]
      refine Finset.measurable_sum _ fun j _ =>
        Measurable.ite (measurableSet_eq.preimage measurable_snd)
          ((hsingle j).1.continuous.measurable.comp haExt_meas) measurable_const
    have hbdd_j : ∀ j : Fin J, ∃ C : ℝ, ∀ x ∈ Set.Icc L R, |ur x (G.θ j)| ≤ C := by
      intro j
      obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image ((hsingle j).1.continuous.abs.continuousOn)
      exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
    choose C hC using hbdd_j
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ j : Fin J, C j) ?_
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs]
    have hle : |ur (aExt t) (G.θ t.2)| ≤ C t.2 := hC t.2 (aExt t) (haExt_bounds t)
    have hnonneg : ∀ j : Fin J, 0 ≤ C j := fun j =>
      (abs_nonneg _).trans (hC j (aExt (0, j)) (haExt_bounds (0, j)))
    exact hle.trans (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ t.2))
  have hu_int_tl : Integrable (fun t => ur (uExt t) (G.θ t.2)) (typeLaw G) := by
    have hmeas : Measurable (fun t : ℝ × Fin J => ur (uExt t) (G.θ t.2)) := by
      have hfn : (fun t : ℝ × Fin J => ur (uExt t) (G.θ t.2)) =
          fun t => ∑ j : Fin J, if t.2 = j then ur (uExt t) (G.θ j) else 0 := by
        ext t; simp
      rw [hfn]
      refine Finset.measurable_sum _ fun j _ =>
        Measurable.ite (measurableSet_eq.preimage measurable_snd)
          ((hsingle j).1.continuous.measurable.comp huExt_meas) measurable_const
    have hbdd_j : ∀ j : Fin J, ∃ C : ℝ, ∀ x ∈ Set.Icc L R, |ur x (G.θ j)| ≤ C := by
      intro j
      obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image ((hsingle j).1.continuous.abs.continuousOn)
      exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
    choose C hC using hbdd_j
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ j : Fin J, C j) ?_
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs]
    have hle : |ur (uExt t) (G.θ t.2)| ≤ C t.2 := hC t.2 (uExt t) (huExt_bounds t)
    have hnonneg : ∀ j : Fin J, 0 ≤ C j := fun j =>
      (abs_nonneg _).trans (hC j (uExt (0, j)) (huExt_bounds (0, j)))
    exact hle.trans (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ t.2))
  have hdiff_eq : mechValue G ur a - mechValue G ur uStar =
      ∫ v in Set.Ioc L R, (∫ t, F t v ∂(typeLaw G)) := by
    have ha_eq : mechValue G ur a = ∫ t, ur (aExt t) (G.θ t.2) ∂(typeLaw G) := by
      rw [mechValue]
      refine integral_congr_ae ?_
      filter_upwards [haExt_ae] with t ht
      rw [ht]
    have hu_eq : mechValue G ur uStar = ∫ t, ur (uExt t) (G.θ t.2) ∂(typeLaw G) := by
      rw [mechValue]
      refine integral_congr_ae ?_
      filter_upwards [huExt_ae] with t ht
      rw [ht]
    rw [ha_eq, hu_eq, ← integral_sub ha_int_tl hu_int_tl]
    have h1 : (∫ t, (ur (aExt t) (G.θ t.2) - ur (uExt t) (G.θ t.2)) ∂(typeLaw G)) =
        ∫ t, (∫ v, Function.uncurry F (t, v) ∂ν) ∂(typeLaw G) := by
      refine integral_congr_ae (ae_of_all _ fun t => (hv_int_eq t).symm)
    rw [h1, ← MeasureTheory.integral_prod (Function.uncurry F) hF_int,
      MeasureTheory.integral_prod_symm (Function.uncurry F) hF_int]
    rfl
  -- Show for every v ∈ Set.Ioc L R, ∫ t, F t v ∂(typeLaw G) ≤ 0
  have hinner_nonpos : ∀ v ∈ Set.Ioc L R, ∫ t, F t v ∂(typeLaw G) ≤ 0 := by
    intro v _
    let Ma : Set (D → ℝ) := (fun t => dataset G t) '' {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ a t}
    let Ta : Set (ℝ × Fin J) := upperSet G Ma
    let Tu : Set (ℝ × Fin J) := {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uStar t}
    have hTa_meas : MeasurableSet Ta := measurableSet_upperSet G Ma
    have hTu_meas : MeasurableSet Tu := by
      have heq : Tu = {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ v ≤ uExt t} := by
        ext t
        constructor
        · rintro ⟨ht1, hvu⟩; exact ⟨ht1, by change v ≤ uStar (clamp t.1, t.2); rwa [hclamp_eq t.1 ht1]⟩
        · rintro ⟨ht1, hvu⟩; exact ⟨ht1, by change v ≤ uStar (clamp t.1, t.2) at hvu; rwa [hclamp_eq t.1 ht1] at hvu⟩
      rw [heq]
      exact (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_le measurable_const huExt_meas)
    have hTa_iff : ∀ t : ℝ × Fin J, t.1 ∈ Set.Icc (0 : ℝ) 1 → (t ∈ Ta ↔ v ≤ a t) := by
      intro t ht1
      constructor
      · rintro ⟨_, m₀, ⟨t₀, ⟨ht₀1, hva₀⟩, rfl⟩, hsend⟩
        exact hva₀.trans (ha t₀ t ht₀1 ht1 hsend)
      · intro hvat
        exact ⟨ht1, dataset G t, ⟨t, ⟨ht1, hvat⟩, rfl⟩, ⟨dataset_nonneg G ht1.1 t.2, le_rfl⟩⟩
    let T_plus : Set (ℝ × Fin J) := Ta \ Tu
    let T_minus : Set (ℝ × Fin J) := Tu \ Ta
    have hTp_meas : MeasurableSet T_plus := hTa_meas.diff hTu_meas
    have hTm_meas : MeasurableSet T_minus := hTu_meas.diff hTa_meas
    -- Express ∫ t, F t v in terms of q_plus and q_minus
    let q_plus : Fin J → ℝ := fun j => (typeLaw G (T_plus ∩ {t : ℝ × Fin J | t.2 = j})).toReal
    let q_minus : Fin J → ℝ := fun j => (typeLaw G (T_minus ∩ {t : ℝ × Fin J | t.2 = j})).toReal
    have hF_eval : ∫ t, F t v ∂(typeLaw G) =
        (∑ j : Fin J, q_plus j * du v j) - (∑ j : Fin J, q_minus j * du v j) := by
      have hae_F : ∀ᵐ t ∂(typeLaw G), F t v =
          (∑ j : Fin J, Set.indicator (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) (fun _ => du v j) t) -
          (∑ j : Fin J, Set.indicator (T_minus ∩ {t : ℝ × Fin J | t.2 = j}) (fun _ => du v j) t) := by
        filter_upwards [typeLaw_ae_Icc G] with t ht1
        have ha_t : aExt t = a t := by change a (clamp t.1, t.2) = a t; rw [hclamp_eq t.1 ht1]
        have hu_t : uExt t = uStar t := by change uStar (clamp t.1, t.2) = uStar t; rw [hclamp_eq t.1 ht1]
        have hTa_t : t ∈ Ta ↔ v ≤ a t := hTa_iff t ht1
        have hTu_t : t ∈ Tu ↔ v ≤ uStar t := ⟨fun h => h.2, fun h => ⟨ht1, h⟩⟩
        have hsum_p : (∑ j : Fin J, Set.indicator (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) (fun _ => du v j) t) =
            if t ∈ T_plus then du v t.2 else 0 := by
          rw [Finset.sum_eq_single t.2]
          · by_cases hp : t ∈ T_plus <;> simp [hp]
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ t.2) h
        have hsum_m : (∑ j : Fin J, Set.indicator (T_minus ∩ {t : ℝ × Fin J | t.2 = j}) (fun _ => du v j) t) =
            if t ∈ T_minus then du v t.2 else 0 := by
          rw [Finset.sum_eq_single t.2]
          · by_cases hm : t ∈ T_minus <;> simp [hm]
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ t.2) h
        rw [hsum_p, hsum_m]
        dsimp only [F]
        rw [ha_t, hu_t]
        by_cases h1 : uStar t < v ∧ v ≤ a t
        · have hp : t ∈ T_plus := ⟨hTa_t.mpr h1.2, fun htu => by linarith [hTu_t.mp htu]⟩
          have hm : t ∉ T_minus := fun hm => hm.2 (hTa_t.mpr h1.2)
          simp [h1, hp, hm]
        · by_cases h2 : a t < v ∧ v ≤ uStar t
          · have hp : t ∉ T_plus := fun hp => by linarith [hTa_t.mp hp.1]
            have hm : t ∈ T_minus := ⟨hTu_t.mpr h2.2, fun hta => by linarith [hTa_t.mp hta]⟩
            simp [h1, h2, hp, hm]
          · have hp : t ∉ T_plus := fun hp => h1 ⟨not_le.mp fun hle => hp.2 (hTu_t.mpr hle), hTa_t.mp hp.1⟩
            have hm : t ∉ T_minus := fun hm => h2 ⟨not_le.mp fun hle => hm.2 (hTa_t.mpr hle), hTu_t.mp hm.1⟩
            simp [h1, h2, hp, hm]
      have hint_p : ∀ j : Fin J, Integrable
          (Set.indicator (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) (fun _ => du v j)) (typeLaw G) := fun j =>
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
          (hTp_meas.inter (measurableSet_eq.preimage measurable_snd))
      have hint_m : ∀ j : Fin J, Integrable
          (Set.indicator (T_minus ∩ {t : ℝ × Fin J | t.2 = j}) (fun _ => du v j)) (typeLaw G) := fun j =>
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
          (hTm_meas.inter (measurableSet_eq.preimage measurable_snd))
      rw [integral_congr_ae hae_F,
        integral_sub (integrable_finsetSum _ fun j _ => hint_p j)
          (integrable_finsetSum _ fun j _ => hint_m j),
        integral_finsetSum _ fun j _ => hint_p j,
        integral_finsetSum _ fun j _ => hint_m j]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hsj : MeasurableSet (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) :=
          hTp_meas.inter (measurableSet_eq.preimage measurable_snd)
        rw [MeasureTheory.integral_indicator hsj, setIntegral_const, smul_eq_mul, Measure.real]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hsj : MeasurableSet (T_minus ∩ {t : ℝ × Fin J | t.2 = j}) :=
          hTm_meas.inter (measurableSet_eq.preimage measurable_snd)
        rw [MeasureTheory.integral_indicator hsj, setIntegral_const, smul_eq_mul, Measure.real]
    -- Part 1: ∑ j, q_plus j * du v j ≤ 0
    have hplus_nonpos : ∑ j : Fin J, q_plus j * du v j ≤ 0 := by
      by_cases hpos_p : 0 < typeLaw G T_plus
      · let Mge_p : Set (D → ℝ) := ⋃ j ∈ Finset.univ.filter (fun j : Fin J => v ≤ G.θ j),
          (fun μ : ℝ => dataset G (μ, j)) '' {μ : ℝ | (μ, j) ∈ T_plus}
        have hMge_meas : MeasurableSet Mge_p := by
          refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
          exact measurableSet_dataset_image G j (hTp_meas.preimage (measurable_id.prodMk measurable_const))
        have hMge_eq : ∀ m, m ∈ Mge_p ↔ ∃ t ∈ T_plus, v ≤ G.θ t.2 ∧ m = dataset G t := by
          intro m
          simp only [Mge_p, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j, hj, μ, hμ, rfl⟩; exact ⟨(μ, j), hμ, hj, rfl⟩
          · rintro ⟨⟨μ, j⟩, hμ, hj, rfl⟩; exact ⟨j, hj, μ, hμ, rfl⟩
        have hpm_Mge : ∀ m ∈ Mge_p, postMean G β m < v := by
          intro m hm
          obtain ⟨t, ht, _, rfl⟩ := (hMge_eq m).mp hm
          have hsend : CanSend (dataset G t) (dataset G t) := ⟨dataset_nonneg G ht.1.1.1 t.2, le_rfl⟩
          have hlt : uStar t < v := not_le.mp fun hle => ht.2 ⟨ht.1.1, hle⟩
          exact (postMean_le_outcomeAt G β hbel hsend).trans_lt hlt
        have hσ_Tge : ∀ t ∈ T_plus, v ≤ G.θ t.2 → σ t Mge_p = 1 := by
          intro t ht hvθ
          have hlt : uStar t < v := not_le.mp fun hle => ht.2 ⟨ht.1.1, hle⟩
          have hnot : ¬ G.θ t.2 < uStar t := not_lt.mpr (hlt.le.trans hvθ)
          rw [(himit t ht.1.1).2.2 hnot, Measure.dirac_apply' _ hMge_meas,
            Set.indicator_of_mem ((hMge_eq _).mpr ⟨t, ht, hvθ, rfl⟩)]
          rfl
        have hae_outside : ∀ᵐ t ∂(typeLaw G), t ∉ T_plus → σ t Mge_p = 0 := by
          filter_upwards [typeLaw_ae_Icc G] with t ht_Icc ht_nTp
          by_contra hne0
          have hnonempty : (Mge_p ∩ {m | CanSend (dataset G t) m ∧
              ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m}).Nonempty := by
            by_contra hem
            rw [Set.not_nonempty_iff_eq_empty] at hem
            have hsub : Mge_p ⊆ {m | ¬ (CanSend (dataset G t) m ∧
                ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m)} := by
              intro m hm hopt_m
              exact Set.notMem_empty m (hem ▸ ⟨hm, hopt_m⟩)
            exact hne0 (measure_mono_null hsub (hopt t ht_Icc))
          obtain ⟨m, hm_Mge, hm_send, hm_opt⟩ := hnonempty
          obtain ⟨t₀, ht₀, _, rfl⟩ := (hMge_eq m).mp hm_Mge
          have ht_in_Ta : t ∈ Ta := by
            obtain ⟨_, m₀, hm₀, hsend₀⟩ := ht₀.1
            exact ⟨ht_Icc, m₀, hm₀, canSend_trans hm_send hsend₀⟩
          have hvu : v ≤ uStar t := by
            by_contra hlt
            exact ht_nTp ⟨ht_in_Ta, fun htu => hlt htu.2⟩
          have hu_eq : uStar t = postMean G β (dataset G t₀) := by
            apply le_antisymm
            · refine csSup_le ⟨_, 0, ⟨le_rfl, dataset_nonneg G ht_Icc.1 t.2⟩, rfl⟩ ?_
              rintro _ ⟨m', hm', rfl⟩; exact hm_opt m' hm'
            · exact postMean_le_outcomeAt G β hbel hm_send
          have hpm_lt : postMean G β (dataset G t₀) < v :=
            hpm_Mge (dataset G t₀) ((hMge_eq _).mpr ⟨t₀, ht₀, ‹_›, rfl⟩)
          linarith
        have hnull_out : jointLaw G σ {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p} = 0 := by
          have hm : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p} :=
            (hTp_meas.compl.preimage measurable_fst).inter (hMge_meas.preimage measurable_snd)
          rw [jointLaw, Measure.compProd_apply hm]
          have hae0 : (fun t : ℝ × Fin J =>
              σ t (Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p})) =ᵐ[typeLaw G]
              fun _ => 0 := by
            filter_upwards [hae_outside] with t ht_out
            by_cases ht : t ∈ T_plus
            · have : Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p} = ∅ := by
                ext m; simp [ht]
              rw [this, measure_empty]
            · have hsub : Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p} ⊆ Mge_p := by
                intro m hm'; exact hm'.2
              exact le_antisymm ((measure_mono hsub).trans (ht_out ht).le) bot_le
          exact lintegral_eq_zero_of_ae_eq_zero hae0
        have hbayes0 := bayes_zero_setIntegral G σ β hmk hbel hbc hMge_meas
        have hpart : {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ Mge_p} =
            {p | p.1 ∈ T_plus ∧ p.2 ∈ Mge_p} ∪ {p | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p} := by
          ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
        have hint_sub : IntegrableOn (fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2 - postMean G β p.2)
            {p | p.1 ∈ T_plus ∧ p.2 ∈ Mge_p} (jointLaw G σ) := by
          have hjoint_fin : IsFiniteMeasure (jointLaw G σ) := by
            constructor
            rw [jointLaw, Measure.compProd_apply MeasurableSet.univ]
            have h1 : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' Set.univ)) = fun _ => 1 := by ext t; simp
            rw [h1, lintegral_one]; exact measure_lt_top (typeLaw G) Set.univ
          have hpm_meas : Measurable (postMean G β) :=
            Finset.measurable_sum _ fun j _ => (hbc.1 j).mul_const (G.θ j)
          refine Integrable.of_bound ?_ (2 * ∑ j : Fin J, |G.θ j|) ?_
          · exact ((Measurable.of_discrete.comp (measurable_snd.comp measurable_fst)).sub
              (hpm_meas.comp measurable_snd)).aestronglyMeasurable
          · refine ae_of_all _ fun p => ?_
            rw [Real.norm_eq_abs]
            have h1 : |G.θ p.1.2| ≤ ∑ j : Fin J, |G.θ j| :=
              Finset.single_le_sum (fun j _ => abs_nonneg (G.θ j)) (Finset.mem_univ p.1.2)
            have h2 : |postMean G β p.2| ≤ ∑ j : Fin J, |G.θ j| := by
              rw [postMean]
              calc |∑ j, β p.2 j * G.θ j|
                  ≤ ∑ j, |β p.2 j * G.θ j| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j, β p.2 j * |G.θ j| := Finset.sum_congr rfl fun j _ => by
                    rw [abs_mul, abs_of_nonneg ((hbel p.2).1 j)]
                _ ≤ ∑ j, 1 * |G.θ j| := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                    ((Finset.single_le_sum (fun i _ => (hbel p.2).1 i) (Finset.mem_univ j)).trans (hbel p.2).2.le)
                    (abs_nonneg _)
                _ = ∑ j, |G.θ j| := by simp
            calc |G.θ p.1.2 - postMean G β p.2| ≤ |G.θ p.1.2| + |postMean G β p.2| := abs_sub _ _
              _ ≤ (∑ j, |G.θ j|) + ∑ j, |G.θ j| := add_le_add h1 h2
              _ = 2 * ∑ j, |G.θ j| := by ring
        have hzero_Tp : ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_plus ∧ p.2 ∈ Mge_p},
            (G.θ p.1.2 - postMean G β p.2) ∂(jointLaw G σ) = 0 := by
          have hdisj : Disjoint {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_plus ∧ p.2 ∈ Mge_p}
              {p | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p} := by
            rw [Set.disjoint_left]; rintro p ⟨h1, _⟩ ⟨h2, _⟩; exact h2 h1
          have hm2 : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p} :=
            (hTp_meas.compl.preimage measurable_fst).inter (hMge_meas.preimage measurable_snd)
          have hint2 : IntegrableOn (fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2 - postMean G β p.2)
              {p | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p} (jointLaw G σ) := by
            rw [IntegrableOn, Measure.restrict_eq_zero.mpr hnull_out]
            exact integrable_zero_measure
          rw [hpart, setIntegral_union hdisj hm2 hint_sub hint2] at hbayes0
          have h0 : ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_plus ∧ p.2 ∈ Mge_p},
              (G.θ p.1.2 - postMean G β p.2) ∂(jointLaw G σ) = 0 := by
            rw [Measure.restrict_eq_zero.mpr hnull_out, integral_zero_measure]
          linarith
        have hle_zero : ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_plus ∧ p.2 ∈ Mge_p},
            (G.θ p.1.2 - v) ∂(jointLaw G σ) ≤ 0 := by
          rw [← hzero_Tp]
          have hm_Tp : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_plus ∧ p.2 ∈ Mge_p} :=
            (hTp_meas.preimage measurable_fst).inter (hMge_meas.preimage measurable_snd)
          have hint_v : IntegrableOn (fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2 - v)
              {p | p.1 ∈ T_plus ∧ p.2 ∈ Mge_p} (jointLaw G σ) := by
            have hjoint_fin : IsFiniteMeasure (jointLaw G σ) := by
              constructor
              rw [jointLaw, Measure.compProd_apply MeasurableSet.univ]
              have h1 : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' Set.univ)) = fun _ => 1 := by ext t; simp
              rw [h1, lintegral_one]; exact measure_lt_top (typeLaw G) Set.univ
            refine Integrable.of_bound
              ((Measurable.of_discrete.comp (measurable_snd.comp measurable_fst)).sub measurable_const).aestronglyMeasurable
              ((∑ j : Fin J, |G.θ j|) + |v|) ?_
            refine ae_of_all _ fun p => ?_
            rw [Real.norm_eq_abs]
            have h1 : |G.θ p.1.2| ≤ ∑ j : Fin J, |G.θ j| :=
              Finset.single_le_sum (fun j _ => abs_nonneg (G.θ j)) (Finset.mem_univ p.1.2)
            exact (abs_sub _ _).trans (add_le_add h1 le_rfl)
          refine setIntegral_mono_on hint_v hint_sub hm_Tp fun p hp => ?_
          exact sub_le_sub_left (hpm_Mge p.2 hp.2).le _
        rw [setIntegral_theta_sub_v G σ hmk hTp_meas hMge_meas v] at hle_zero
        have hsum_q_le : ∑ j : Fin J, (G.θ j - v) * q_plus j ≤ 0 := by
          refine le_trans ?_ hle_zero
          refine Finset.sum_le_sum fun j _ => ?_
          have hj_eq : jointLaw G σ {p | p.1 ∈ T_plus ∧ p.1.2 = j ∧ p.2 ∈ Mge_p} =
              ∫⁻ t in (T_plus ∩ {t : ℝ × Fin J | t.2 = j}), σ t Mge_p ∂(typeLaw G) :=
            jointLaw_slice_inter G σ hTp_meas j hMge_meas
          by_cases hvθ : v ≤ G.θ j
          · have hcongr : Set.EqOn (fun t : ℝ × Fin J => σ t Mge_p) (fun _ => 1)
                (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) := by
              intro t ⟨ht, ht2⟩
              exact hσ_Tge t ht (by show v ≤ G.θ t.2; rw [ht2]; exact hvθ)
            have hTj : MeasurableSet (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) :=
              hTp_meas.inter (measurableSet_eq.preimage measurable_snd)
            rw [hj_eq, setLIntegral_congr_fun hTj hcongr, setLIntegral_one]
          · have hj_le : (jointLaw G σ {p | p.1 ∈ T_plus ∧ p.1.2 = j ∧ p.2 ∈ Mge_p}).toReal ≤ q_plus j := by
              refine ENNReal.toReal_mono (measure_lt_top (typeLaw G) _).ne ?_
              rw [hj_eq]
              have hTj : MeasurableSet (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) :=
                hTp_meas.inter (measurableSet_eq.preimage measurable_snd)
              calc ∫⁻ t in (T_plus ∩ {t : ℝ × Fin J | t.2 = j}), σ t Mge_p ∂(typeLaw G)
                  ≤ ∫⁻ _ in (T_plus ∩ {t : ℝ × Fin J | t.2 = j}), 1 ∂(typeLaw G) :=
                    setLIntegral_mono' hTj fun t _ => (measure_mono (Set.subset_univ _)).trans (measure_univ).le
                _ = typeLaw G (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) := setLIntegral_one _
            exact mul_le_mul_of_nonpos_left hj_le (sub_nonpos.mpr (not_le.mp hvθ).le)
        have htot_p : 0 < (typeLaw G T_plus).toReal :=
          ENNReal.toReal_pos hpos_p.ne' (measure_lt_top (typeLaw G) T_plus).ne
        have hsum_qp : ∑ j : Fin J, q_plus j = (typeLaw G T_plus).toReal := by
          rw [← typeLaw_measure_sum_slices G hTp_meas, ENNReal.toReal_sum]
          intro j _; exact (measure_lt_top (typeLaw G) _).ne
        let p_plus : Fin J → ℝ := fun j => q_plus j / (typeLaw G T_plus).toReal
        have hp_plus : IsBeliefVec p_plus := by
          refine ⟨fun j => div_nonneg ENNReal.toReal_nonneg htot_p.le, ?_⟩
          rw [← Finset.sum_div, hsum_qp, div_self htot_p.ne']
        have hmean_le : ∑ j : Fin J, p_plus j * G.θ j ≤ v := by
          have hmul : ∑ j : Fin J, (G.θ j - v) * p_plus j ≤ 0 := by
            have : ∑ j : Fin J, (G.θ j - v) * p_plus j =
                (∑ j : Fin J, (G.θ j - v) * q_plus j) / (typeLaw G T_plus).toReal := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by simp [p_plus, mul_div_assoc]
            rw [this]
            exact div_nonpos_of_nonpos_of_nonneg hsum_q_le htot_p.le
          have hexp : ∑ j : Fin J, (G.θ j - v) * p_plus j =
              (∑ j : Fin J, p_plus j * G.θ j) - v := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_plus.2, mul_one]
            congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
          linarith
        have hdu_le := hdu_belief_nonpos p_plus hp_plus v hmean_le
        have hscale : ∑ j : Fin J, q_plus j * du v j =
            (typeLaw G T_plus).toReal * ∑ j : Fin J, p_plus j * du v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            dsimp only [p_plus]
            field_simp [htot_p.ne']
        rw [hscale]
        exact mul_nonpos_of_nonneg_of_nonpos htot_p.le hdu_le
      · have h0 : typeLaw G T_plus = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos_p)
        have hq0 : ∀ j : Fin J, q_plus j = 0 := by
          intro j
          have hle : typeLaw G (T_plus ∩ {t : ℝ × Fin J | t.2 = j}) ≤ typeLaw G T_plus :=
            measure_mono Set.inter_subset_left
          rw [h0, nonpos_iff_eq_zero] at hle
          simp [q_plus, hle]
        simp [hq0]
    -- Part 2: 0 ≤ ∑ j, q_minus j * du v j
    have hminus_nonneg : 0 ≤ ∑ j : Fin J, q_minus j * du v j := by
      by_cases hpos_m : 0 < typeLaw G T_minus
      · let MaUp : Set (D → ℝ) := {m : D → ℝ | ∃ m₀ ∈ Ma, CanSend m m₀}
        have hMaUp_meas : MeasurableSet MaUp := measurableSet_upward_canSend_image G a ha v
        let M_up : Set (D → ℝ) := (completeDatasets G ∩ {m : D → ℝ | v ≤ postMean G β m}) \ MaUp
        have hpm_meas : Measurable (postMean G β) :=
          Finset.measurable_sum _ fun j _ => (hbc.1 j).mul_const (G.θ j)
        have hMup_meas : MeasurableSet M_up :=
          ((measurableSet_completeDatasets G).inter (measurableSet_le measurable_const hpm_meas)).diff hMaUp_meas
        have hσ_Tm : ∀ t ∈ T_minus, σ t M_up = 1 := by
          intro t ht
          have ht1 : t.1 ∈ Set.Icc (0 : ℝ) 1 := ht.1.1
          have hvu : v ≤ uStar t := ht.1.2
          have hnull_compl : σ t M_upᶜ = 0 := by
            have hsub : M_upᶜ ⊆ (completeDatasets G)ᶜ ∪
                {m | ¬ (CanSend (dataset G t) m ∧
                  ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m)} := by
              intro m hm
              rw [Set.mem_compl_iff] at hm
              by_cases hc : m ∈ completeDatasets G
              · right
                rintro ⟨hsend, hm_opt⟩
                apply hm
                have hu_eq : uStar t = postMean G β m := by
                  apply le_antisymm
                  · refine csSup_le ⟨_, 0, ⟨le_rfl, dataset_nonneg G ht1.1 t.2⟩, rfl⟩ ?_
                    rintro _ ⟨m', hm', rfl⟩; exact hm_opt m' hm'
                  · exact postMean_le_outcomeAt G β hbel hsend
                refine ⟨⟨hc, ?_⟩, ?_⟩
                · change v ≤ postMean G β m; linarith
                · rintro ⟨m₀, hm₀, hsend₀⟩
                  exact ht.2 ⟨ht1, m₀, hm₀, canSend_trans hsend hsend₀⟩
              · exact Or.inl hc
            refine measure_mono_null hsub (measure_union_null (himit t ht1).1 (hopt t ht1))
          have h1 := measure_add_measure_compl hMup_meas (μ := σ t)
          rw [measure_univ, hnull_compl, add_zero] at h1
          exact h1
        have hnull_neg : jointLaw G σ {p : (ℝ × Fin J) × (D → ℝ) |
            p.1 ∉ T_minus ∧ p.2 ∈ M_up ∧ postMean G β p.2 < G.θ p.1.2} = 0 := by
          have hm : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) |
              p.1 ∉ T_minus ∧ p.2 ∈ M_up ∧ postMean G β p.2 < G.θ p.1.2} :=
            (hTm_meas.compl.preimage measurable_fst).inter
              ((hMup_meas.preimage measurable_snd).inter
                (measurableSet_lt (hpm_meas.comp measurable_snd)
                  (Measurable.of_discrete.comp (measurable_snd.comp measurable_fst))))
          rw [jointLaw, Measure.compProd_apply hm]
          have hae0 : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) |
              p.1 ∉ T_minus ∧ p.2 ∈ M_up ∧ postMean G β p.2 < G.θ p.1.2})) =ᵐ[typeLaw G]
              fun _ => 0 := by
            filter_upwards [typeLaw_ae_Icc G] with t ht1
            by_cases ht : t ∈ T_minus
            · have : Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) |
                  p.1 ∉ T_minus ∧ p.2 ∈ M_up ∧ postMean G β p.2 < G.θ p.1.2} = ∅ := by
                ext m; simp [ht]
              rw [this, measure_empty]
            · by_cases hlt : G.θ t.2 < uStar t
              · have hsub : Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) |
                    p.1 ∉ T_minus ∧ p.2 ∈ M_up ∧ postMean G β p.2 < G.θ p.1.2} ⊆
                    {m | ¬ (CanSend (dataset G t) m ∧
                      ∀ m', CanSend (dataset G t) m' → postMean G β m' ≤ postMean G β m)} := by
                  intro m ⟨_, _, hpm_lt⟩ ⟨hsend, hm_opt⟩
                  have hu_eq : uStar t = postMean G β m := by
                    apply le_antisymm
                    · refine csSup_le ⟨_, 0, ⟨le_rfl, dataset_nonneg G ht1.1 t.2⟩, rfl⟩ ?_
                      rintro _ ⟨m', hm', rfl⟩; exact hm_opt m' hm'
                    · exact postMean_le_outcomeAt G β hbel hsend
                  linarith
                exact measure_mono_null hsub (hopt t ht1)
              · have hsub : Prod.mk t ⁻¹' {p : (ℝ × Fin J) × (D → ℝ) |
                    p.1 ∉ T_minus ∧ p.2 ∈ M_up ∧ postMean G β p.2 < G.θ p.1.2} ⊆ {dataset G t}ᶜ := by
                  intro m ⟨_, hm_Mup, _⟩ hmeq
                  rw [Set.mem_singleton_iff] at hmeq
                  subst hmeq
                  apply ht
                  refine ⟨⟨ht1, ?_⟩, ?_⟩
                  · exact hm_Mup.1.2.trans (postMean_le_outcomeAt G β hbel ⟨dataset_nonneg G ht1.1 t.2, le_rfl⟩)
                  · rintro ⟨_, m₀, hm₀, hsend⟩
                    exact hm_Mup.2 ⟨m₀, hm₀, hsend⟩
                have hdir := (himit t ht1).2.2 hlt
                have : σ t {dataset G t}ᶜ = 0 := by
                  rw [hdir, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
                  simp
                exact measure_mono_null hsub this
          exact lintegral_eq_zero_of_ae_eq_zero hae0
        have hbayes0 := bayes_zero_setIntegral G σ β hmk hbel hbc hMup_meas
        have hjoint_fin : IsFiniteMeasure (jointLaw G σ) := by
          constructor
          rw [jointLaw, Measure.compProd_apply MeasurableSet.univ]
          have h1 : (fun t : ℝ × Fin J => σ t (Prod.mk t ⁻¹' Set.univ)) = fun _ => 1 := by ext t; simp
          rw [h1, lintegral_one]; exact measure_lt_top (typeLaw G) Set.univ
        have hint_fn : Integrable (fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2 - postMean G β p.2) (jointLaw G σ) := by
          refine Integrable.of_bound ?_ (2 * ∑ j : Fin J, |G.θ j|) ?_
          · exact ((Measurable.of_discrete.comp (measurable_snd.comp measurable_fst)).sub
              (hpm_meas.comp measurable_snd)).aestronglyMeasurable
          · refine ae_of_all _ fun p => ?_
            rw [Real.norm_eq_abs]
            have h1 : |G.θ p.1.2| ≤ ∑ j : Fin J, |G.θ j| :=
              Finset.single_le_sum (fun j _ => abs_nonneg (G.θ j)) (Finset.mem_univ p.1.2)
            have h2 : |postMean G β p.2| ≤ ∑ j : Fin J, |G.θ j| := by
              rw [postMean]
              calc |∑ j, β p.2 j * G.θ j|
                  ≤ ∑ j, |β p.2 j * G.θ j| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j, β p.2 j * |G.θ j| := Finset.sum_congr rfl fun j _ => by
                    rw [abs_mul, abs_of_nonneg ((hbel p.2).1 j)]
                _ ≤ ∑ j, 1 * |G.θ j| := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                    ((Finset.single_le_sum (fun i _ => (hbel p.2).1 i) (Finset.mem_univ j)).trans (hbel p.2).2.le)
                    (abs_nonneg _)
                _ = ∑ j, |G.θ j| := by simp
            calc |G.θ p.1.2 - postMean G β p.2| ≤ |G.θ p.1.2| + |postMean G β p.2| := abs_sub _ _
              _ ≤ (∑ j, |G.θ j|) + ∑ j, |G.θ j| := add_le_add h1 h2
              _ = 2 * ∑ j, |G.θ j| := by ring
        have hpart : {p : (ℝ × Fin J) × (D → ℝ) | p.2 ∈ M_up} =
            {p | p.1 ∈ T_minus ∧ p.2 ∈ M_up} ∪ {p | p.1 ∉ T_minus ∧ p.2 ∈ M_up} := by
          ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
        have hdisj : Disjoint {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_minus ∧ p.2 ∈ M_up}
            {p | p.1 ∉ T_minus ∧ p.2 ∈ M_up} := by
          rw [Set.disjoint_left]; rintro p ⟨h1, _⟩ ⟨h2, _⟩; exact h2 h1
        have hm2 : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_minus ∧ p.2 ∈ M_up} :=
          (hTm_meas.compl.preimage measurable_fst).inter (hMup_meas.preimage measurable_snd)
        rw [hpart, setIntegral_union hdisj hm2 hint_fn.integrableOn hint_fn.integrableOn] at hbayes0
        have hout_nonpos : ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∉ T_minus ∧ p.2 ∈ M_up},
            (G.θ p.1.2 - postMean G β p.2) ∂(jointLaw G σ) ≤ 0 := by
          refine integral_nonpos_of_ae ?_
          change ∀ᵐ p ∂((jointLaw G σ).restrict {p | p.1 ∉ T_minus ∧ p.2 ∈ M_up}),
            G.θ p.1.2 - postMean G β p.2 ≤ 0
          rw [ae_restrict_iff' hm2]
          have hae0 : ∀ᵐ p ∂(jointLaw G σ), ¬ (p.1 ∉ T_minus ∧ p.2 ∈ M_up ∧ postMean G β p.2 < G.θ p.1.2) :=
            ae_iff.mpr (by simpa using hnull_neg)
          filter_upwards [hae0] with p hp ⟨hp1, hp2⟩
          by_contra hlt
          push Not at hlt
          exact hp ⟨hp1, hp2, by linarith⟩
        have hin_nonneg : 0 ≤ ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_minus ∧ p.2 ∈ M_up},
            (G.θ p.1.2 - postMean G β p.2) ∂(jointLaw G σ) := by linarith
        have hle_v : ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_minus ∧ p.2 ∈ M_up},
            (G.θ p.1.2 - postMean G β p.2) ∂(jointLaw G σ) ≤
            ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_minus ∧ p.2 ∈ M_up},
            (G.θ p.1.2 - v) ∂(jointLaw G σ) := by
          have hm1 : MeasurableSet {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_minus ∧ p.2 ∈ M_up} :=
            (hTm_meas.preimage measurable_fst).inter (hMup_meas.preimage measurable_snd)
          have hint_v : IntegrableOn (fun p : (ℝ × Fin J) × (D → ℝ) => G.θ p.1.2 - v)
              {p | p.1 ∈ T_minus ∧ p.2 ∈ M_up} (jointLaw G σ) := by
            refine Integrable.of_bound
              ((Measurable.of_discrete.comp (measurable_snd.comp measurable_fst)).sub measurable_const).aestronglyMeasurable
              ((∑ j : Fin J, |G.θ j|) + |v|) ?_
            refine ae_of_all _ fun p => ?_
            rw [Real.norm_eq_abs]
            have h1 : |G.θ p.1.2| ≤ ∑ j : Fin J, |G.θ j| :=
              Finset.single_le_sum (fun j _ => abs_nonneg (G.θ j)) (Finset.mem_univ p.1.2)
            exact (abs_sub _ _).trans (add_le_add h1 le_rfl)
          refine setIntegral_mono_on hint_fn.integrableOn hint_v hm1 fun p hp => ?_
          exact sub_le_sub_left hp.2.1.2 _
        have hsum_q_ge : 0 ≤ ∑ j : Fin J, (G.θ j - v) * q_minus j := by
          have hv_nonneg : 0 ≤ ∫ p in {p : (ℝ × Fin J) × (D → ℝ) | p.1 ∈ T_minus ∧ p.2 ∈ M_up},
              (G.θ p.1.2 - v) ∂(jointLaw G σ) := hin_nonneg.trans hle_v
          rw [setIntegral_theta_sub_v G σ hmk hTm_meas hMup_meas v] at hv_nonneg
          have heq_sums : ∑ j : Fin J, (G.θ j - v) * (jointLaw G σ {p | p.1 ∈ T_minus ∧ p.1.2 = j ∧ p.2 ∈ M_up}).toReal =
              ∑ j : Fin J, (G.θ j - v) * q_minus j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj_eq := jointLaw_slice_inter G σ hTm_meas j hMup_meas
            have hcongr : Set.EqOn (fun t : ℝ × Fin J => σ t M_up) (fun _ => 1)
                (T_minus ∩ {t : ℝ × Fin J | t.2 = j}) := fun t ht => hσ_Tm t ht.1
            have hTj : MeasurableSet (T_minus ∩ {t : ℝ × Fin J | t.2 = j}) :=
              hTm_meas.inter (measurableSet_eq.preimage measurable_snd)
            rw [hj_eq, setLIntegral_congr_fun hTj hcongr, setLIntegral_one]
          linarith
        have htot_m : 0 < (typeLaw G T_minus).toReal :=
          ENNReal.toReal_pos hpos_m.ne' (measure_lt_top (typeLaw G) T_minus).ne
        have hsum_qm : ∑ j : Fin J, q_minus j = (typeLaw G T_minus).toReal := by
          rw [← typeLaw_measure_sum_slices G hTm_meas, ENNReal.toReal_sum]
          intro j _; exact (measure_lt_top (typeLaw G) _).ne
        let p_minus : Fin J → ℝ := fun j => q_minus j / (typeLaw G T_minus).toReal
        have hp_minus : IsBeliefVec p_minus := by
          refine ⟨fun j => div_nonneg ENNReal.toReal_nonneg htot_m.le, ?_⟩
          rw [← Finset.sum_div, hsum_qm, div_self htot_m.ne']
        have hmean_ge : v ≤ ∑ j : Fin J, p_minus j * G.θ j := by
          have hmul : 0 ≤ ∑ j : Fin J, (G.θ j - v) * p_minus j := by
            have : ∑ j : Fin J, (G.θ j - v) * p_minus j =
                (∑ j : Fin J, (G.θ j - v) * q_minus j) / (typeLaw G T_minus).toReal := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by simp [p_minus, mul_div_assoc]
            rw [this]
            exact div_nonneg hsum_q_ge htot_m.le
          have hexp : ∑ j : Fin J, (G.θ j - v) * p_minus j =
              (∑ j : Fin J, p_minus j * G.θ j) - v := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_minus.2, mul_one]
            congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
          linarith
        have hdu_ge := hdu_belief_nonneg p_minus hp_minus v hmean_ge
        have hscale : ∑ j : Fin J, q_minus j * du v j =
            (typeLaw G T_minus).toReal * ∑ j : Fin J, p_minus j * du v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            dsimp only [p_minus]
            field_simp [htot_m.ne']
        rw [hscale]
        exact mul_nonneg htot_m.le hdu_ge
      · have h0 : typeLaw G T_minus = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos_m)
        have hq0 : ∀ j : Fin J, q_minus j = 0 := by
          intro j
          have hle : typeLaw G (T_minus ∩ {t : ℝ × Fin J | t.2 = j}) ≤ typeLaw G T_minus :=
            measure_mono Set.inter_subset_left
          rw [h0, nonpos_iff_eq_zero] at hle
          simp [q_minus, hle]
        simp [hq0]
    linarith
  have hfinal : mechValue G ur a - mechValue G ur uStar ≤ 0 := by
    rw [hdiff_eq]
    exact MeasureTheory.setIntegral_nonpos measurableSet_Ioc hinner_nonpos
  linarith
