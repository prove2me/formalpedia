-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:17:01.240241+00:00
-- url     : https://prove2.me/submissions/c1ecfc1e-6000-47e5-9b9b-e0a27e4365da

import Theorems.hex_67.hex_c9.Thm_SpatialHalfspace_FullLabels_cut_info_bound_avg
import Theorems.hex_bb.hex_f6.Thm_SpatialHalfspace_FullLabels_lemma_4_2

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace

namespace D2Aux
open SpatialHalfspace.FullLabels

lemma avg_comp {U : Type} [Fintype U] [DecidableEq U] {m : ℕ} (term : Fin m → U)
    (hterm : Function.Injective term) (H : (Fin m → Bool) → ℝ≥0∞) :
    ((Fintype.card (U → Bool) : ℝ≥0∞))⁻¹ * ∑ τ : U → Bool, H (fun i => τ (term i)) =
      ((Fintype.card (Fin m → Bool) : ℝ≥0∞))⁻¹ * ∑ σ, H σ := by
  classical
  let R := {u // ¬ u ∈ Set.range term}
  let e : (U → Bool) ≃ (Fin m → Bool) × (R → Bool) :=
    (Equiv.piEquivPiSubtypeProd (fun u => u ∈ Set.range term) (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective term hterm).symm (Equiv.refl Bool))
        (Equiv.refl _))
  have he : ∀ τ, (e τ).1 = fun i => τ (term i) := by
    intro τ; funext i
    simp [e, Equiv.arrowCongr_apply, Equiv.piEquivPiSubtypeProd]
  have hsum : ∑ τ : U → Bool, H (fun i => τ (term i)) =
      (Fintype.card (R → Bool) : ℝ≥0∞) * ∑ σ, H σ := by
    calc ∑ τ : U → Bool, H (fun i => τ (term i)) = ∑ τ : U → Bool, H (e τ).1 := by
          simp_rw [he]
      _ = ∑ p : (Fin m → Bool) × (R → Bool), H p.1 := Equiv.sum_comp e (fun p => H p.1)
      _ = ∑ σ : Fin m → Bool, ∑ _ρ : R → Bool, H σ := Fintype.sum_prod_type _
      _ = _ := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw [Finset.mul_sum]
  have hcard : (Fintype.card (U → Bool) : ℝ≥0∞) =
      (Fintype.card (Fin m → Bool) : ℝ≥0∞) * (Fintype.card (R → Bool) : ℝ≥0∞) := by
    rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; rfl
  rw [hsum, hcard, ENNReal.mul_inv (by simp) (by simp), mul_assoc, ← mul_assoc _ (Fintype.card (R → Bool) : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

lemma uniform_singleton {m : ℕ} (σ : Fin m → Bool) :
    (uniformOn Set.univ : Measure (Fin m → Bool)) {σ} = ((Fintype.card (Fin m → Bool) : ℝ≥0∞))⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, one_div]

lemma uniform_lintegral {m : ℕ} (H : (Fin m → Bool) → ℝ≥0∞) :
    ∫⁻ σ, H σ ∂(uniformOn Set.univ : Measure (Fin m → Bool)) =
      ((Fintype.card (Fin m → Bool) : ℝ≥0∞))⁻¹ * ∑ σ, H σ := by
  rw [lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [uniform_singleton, mul_comm]

variable {U : Type} [Fintype U] [DecidableEq U] {Inp : Type} [MeasurableSpace Inp] {m : ℕ}

/-- the per-terminal kernel -/
noncomputable def κ (term : Fin m → U) (enc : Fin m → Bool → Inp) (x0 : U → Inp) (u : U) (b : Bool) :
    Measure Inp :=
  Measure.dirac (Function.extend term (fun i => enc i b) x0 u)

lemma pi_kappa (term : Fin m → U) (hterm : Function.Injective term) (enc : Fin m → Bool → Inp)
    (x0 : U → Inp) (τ : U → Bool) :
    (Measure.pi fun u => κ term enc x0 u (τ u)) =
      Measure.dirac (Function.extend term (fun i => enc i (τ (term i))) x0) := by
  have : (fun u => κ term enc x0 u (τ u)) =
      fun u => Measure.dirac (Function.extend term (fun i => enc i (τ (term i))) x0 u) := by
    funext u
    unfold κ
    by_cases h : ∃ i, term i = u
    · obtain ⟨i, rfl⟩ := h
      rw [hterm.extend_apply, hterm.extend_apply]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
  rw [this, ← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]


/-- the input vector for bits `σ` -/
noncomputable def xf (term : Fin m → U) (enc : Fin m → Bool → Inp) (x0 : U → Inp) (σ : Fin m → Bool) :
    U → Inp := Function.extend term (fun i => enc i (σ i)) x0

lemma legal_dirac {p : ℕ} {S : Substrate p U} {Out : Type} (Pr : Protocol S Inp Out)
    (term : Fin m → U) (enc : Fin m → Bool → Inp) (x0 : U → Inp)
    (hlegal : Pr.Legal ((uniformOn Set.univ : Measure (Fin m → Bool)).map (xf term enc x0)))
    (σ : Fin m → Bool) : Pr.Legal (Measure.dirac (xf term enc x0 σ)) := by
  have hac : Measure.dirac (xf term enc x0 σ) ≪
      (uniformOn Set.univ : Measure (Fin m → Bool)).map (xf term enc x0) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.map_apply (measurable_of_countable _) hs] at h0
    rw [Measure.dirac_apply' _ hs]
    by_contra hne
    have hx : xf term enc x0 σ ∈ s := by
      by_contra hx; exact hne (by simp [Set.indicator_of_notMem hx])
    have : (uniformOn Set.univ : Measure (Fin m → Bool)) {σ} ≤
        (uniformOn Set.univ : Measure (Fin m → Bool)) (xf term enc x0 ⁻¹' s) :=
      measure_mono (by simpa using hx)
    rw [h0, uniform_singleton] at this
    simp at this
  exact ⟨(hac.prod (Measure.AbsolutelyContinuous.refl _)).ae_le hlegal.ae_terminates,
    hlegal.prefixFree, hlegal.cutReplay⟩

lemma expLen_avg {p : ℕ} {S : Substrate p U} {Out : Type} (Pr : Protocol S Inp Out)
    (term : Fin m → U) (hterm : Function.Injective term) (enc : Fin m → Bool → Inp) (x0 : U → Inp)
    (hmeas : Pr.MeasurableTranscripts) (e : S.Edge) :
    ((Fintype.card (U → Bool) : ℝ≥0∞))⁻¹ *
        ∑ τ : U → Bool, Pr.expLen (Measure.pi fun u => κ term enc x0 u (τ u)) e =
      Pr.expLen ((uniformOn Set.univ : Measure (Fin m → Bool)).map (xf term enc x0)) e := by
  have hf : Measurable fun xR : (U → Inp) × Pr.Tape => ((Pr.transcript xR.1 xR.2 e).len : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun T : Transcript => ((T.len : ℕ∞) : ℝ≥0∞))).comp (hmeas e)
  set H : (Fin m → Bool) → ℝ≥0∞ := fun σ =>
    ∫⁻ R, ((Pr.transcript (xf term enc x0 σ) R e).len : ℝ≥0∞) ∂Pr.tapeLaw
  have h1 : ∀ τ : U → Bool, Pr.expLen (Measure.pi fun u => κ term enc x0 u (τ u)) e =
      H (fun i => τ (term i)) := by
    intro τ
    unfold Protocol.expLen
    rw [pi_kappa term hterm, Measure.dirac_prod, lintegral_map hf measurable_prodMk_left]
    rfl
  simp_rw [h1]
  rw [avg_comp term hterm H]
  unfold Protocol.expLen
  rw [lintegral_prod _ hf.aemeasurable, lintegral_map (hf.lintegral_prod_right') (measurable_of_countable _),
    uniform_lintegral]


/-- root estimate of the terminal bits -/
noncomputable def est (term : Fin m → U) (h : Fin m → Bool) (u : U) : Bool := by
  classical
  exact if hu : ∃ i, term i = u then h hu.choose else false

lemma est_term (term : Fin m → U) (hterm : Function.Injective term) (h : Fin m → Bool) (i : Fin m) :
    est term h (term i) = h i := by
  have hc : (⟨i, rfl⟩ : ∃ j, term j = term i).choose = i :=
    hterm (⟨i, rfl⟩ : ∃ j, term j = term i).choose_spec
  simp only [est, dif_pos (⟨i, rfl⟩ : ∃ j, term j = term i), hc]

lemma card_eq_hd (term : Fin m → U) (hterm : Function.Injective term) (h σ : Fin m → Bool)
    (τ : U → Bool) (hτ : ∀ i, τ (term i) = σ i) :
    ((Finset.univ.map ⟨term, hterm⟩).filter fun u => est term h u ≠ τ u).card = hammingDist σ h := by
  classical
  have : ((Finset.univ.map ⟨term, hterm⟩).filter fun u => est term h u ≠ τ u) =
      (Finset.univ.filter fun i => σ i ≠ h i).map ⟨term, hterm⟩ := by
    ext u
    rw [Finset.mem_filter, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨⟨i, -, hi⟩, h2⟩
      subst hi
      simp only [Function.Embedding.coeFn_mk, est_term term hterm, hτ] at h2 ⊢
      exact ⟨i, by simpa [ne_comm] using h2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      simp only [Function.Embedding.coeFn_mk, est_term term hterm, hτ]
      refine ⟨⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact fun h' => hi h'.symm
  rw [this, Finset.card_map]; rfl

lemma rec_avg {p : ℕ} {S : Substrate p U} (Pr : Protocol S Inp (Fin m → Bool))
    (term : Fin m → U) (hterm : Function.Injective term) (enc : Fin m → Bool → Inp) (x0 : U → Inp)
    (hout : Measurable fun xR : (U → Inp) × Pr.Tape => Pr.rootOutput xR.1 xR.2)
    (hrec : ENNReal.ofReal (2 / 3) ≤ ((uniformOn Set.univ : Measure (Fin m → Bool)).prod Pr.tapeLaw)
      {σR | (hammingDist σR.1
        (Pr.rootOutput (Function.extend term (fun i => enc i (σR.1 i)) x0) σR.2) : ℝ) ≤ (m : ℝ) / 8}) :
    ENNReal.ofReal (2 / 3) ≤ ((Fintype.card (U → Bool) : ℝ≥0∞))⁻¹ *
        ∑ τ : U → Bool, ((Measure.pi fun u => κ term enc x0 u (τ u)).prod Pr.tapeLaw)
          {xR | ((Finset.univ.map ⟨term, hterm⟩).filter fun u =>
            est term (Pr.rootOutput xR.1 xR.2) u ≠ τ u).card ≤ m / 8} := by
  classical
  set G : (Fin m → Bool) → ℝ≥0∞ := fun σ => Pr.tapeLaw
    {R | (hammingDist σ (Pr.rootOutput (xf term enc x0 σ) R) : ℝ) ≤ (m : ℝ) / 8}
  have hΦ : Measurable fun σR : (Fin m → Bool) × Pr.Tape =>
      (σR.1, Pr.rootOutput (xf term enc x0 σR.1) σR.2) :=
    measurable_fst.prodMk (hout.comp (((measurable_of_countable (xf term enc x0)).comp measurable_fst).prodMk measurable_snd))
  have hE : MeasurableSet {σR : (Fin m → Bool) × Pr.Tape | (hammingDist σR.1
        (Pr.rootOutput (Function.extend term (fun i => enc i (σR.1 i)) x0) σR.2) : ℝ) ≤ (m : ℝ) / 8} :=
    hΦ (Set.to_countable {w : (Fin m → Bool) × (Fin m → Bool) | (hammingDist w.1 w.2 : ℝ) ≤ (m : ℝ) / 8}).measurableSet
  rw [Measure.prod_apply hE, uniform_lintegral, ← avg_comp term hterm] at hrec
  refine hrec.trans ?_
  gcongr with τ
  rw [pi_kappa term hterm, Measure.dirac_prod]
  have hmeasS : MeasurableSet {xR : (U → Inp) × Pr.Tape | ((Finset.univ.map ⟨term, hterm⟩).filter fun u =>
            est term (Pr.rootOutput xR.1 xR.2) u ≠ τ u).card ≤ m / 8} := by
    have : Measurable fun xR : (U → Inp) × Pr.Tape => Pr.rootOutput xR.1 xR.2 := hout
    exact this (Set.to_countable {h : Fin m → Bool | ((Finset.univ.map ⟨term, hterm⟩).filter fun u =>
            est term h u ≠ τ u).card ≤ m / 8}).measurableSet
  rw [Measure.map_apply measurable_prodMk_left hmeasS]
  apply measure_mono
  intro R hR
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hR ⊢
  rw [card_eq_hd term hterm _ (fun i => τ (term i)) τ (fun i => rfl)]
  have h8 : hammingDist (fun i => τ (term i)) (Pr.rootOutput (Function.extend term
      (fun i => enc i (τ (term i))) x0) R) * 8 ≤ m := by
    have : ((hammingDist (fun i => τ (term i)) (Pr.rootOutput (Function.extend term
      (fun i => enc i (τ (term i))) x0) R) * 8 : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 h8


open Classical in
lemma terminals_in_ball {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) (t : ℝ) (ht : 0 ≤ t) :
    ((Finset.univ.filter fun u => S.ι u ∈ S.ball t).card : ℝ) ≤ (2 * t + 1) ^ p := by
  set g : U → Phys p := fun u => S.φ (S.ι u) with hg
  have ginj : Function.Injective g := by
    intro u v h
    by_contra hne
    have := S.unit_sep u v hne
    have h' : S.φ (S.ι u) = S.φ (S.ι v) := h
    rw [h', dist_self] at this; linarith
  have hA : ∀ x ∈ Set.range g, ∀ y ∈ Set.range g, x ≠ y → 1 ≤ dist x y := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    exact S.unit_sep u v (fun h => hne (h ▸ rfl))
  obtain ⟨hfin, hcard⟩ := (lemma_4_2 p).1 (Set.range g) hA (S.φ S.root) t ht
  have hsub : g '' ↑(Finset.univ.filter fun u => S.ι u ∈ S.ball t) ⊆
      Set.range g ∩ Metric.closedBall (S.φ S.root) t := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Finset.coe_filter] at hu
    have hu' : S.ι u ∈ S.ball t := by simpa using hu
    refine ⟨⟨u, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall]; exact hu'
  calc ((Finset.univ.filter fun u => S.ι u ∈ S.ball t).card : ℝ)
      = ((g '' ↑(Finset.univ.filter fun u => S.ι u ∈ S.ball t)).ncard : ℝ) := by
        rw [Set.ncard_image_of_injective _ ginj, Set.ncard_coe_finset]
    _ ≤ ((Set.range g ∩ Metric.closedBall (S.φ S.root) t).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ _ := hcard

lemma cutTraffic_ball_meas {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) {Inp Out : Type}
    [MeasurableSpace Inp] (Pr : Protocol S Inp Out) (ν : Measure (U → Inp)) :
    Measurable fun t : ℝ => Pr.cutTraffic ν (S.ball t) := by
  classical
  unfold Protocol.cutTraffic
  refine Finset.measurable_sum _ fun e _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {t : ℝ | e ∈ S.boundary (S.ball t)} =
      (Set.Ici (S.rootDist e.1.1) ∩ (Set.Ici (S.rootDist e.1.2))ᶜ) ∪
        ((Set.Ici (S.rootDist e.1.1))ᶜ ∩ Set.Ici (S.rootDist e.1.2)) := by
    ext t; simp [Substrate.boundary, Substrate.ball]
  rw [this]
  exact ((measurableSet_Ici.inter measurableSet_Ici.compl).union
    (measurableSet_Ici.compl.inter measurableSet_Ici))


lemma ball_radius_bound (p : ℕ) (hp : 1 ≤ p) (q t : ℝ) (hq1 : (2 : ℝ) ^ (p + 1) ≤ q)
    (ht0 : 0 ≤ t) (ht : t ≤ (q / 2) ^ (1 / (p : ℝ)) / 4) : (2 * t + 1) ^ p ≤ q / 2 := by
  have hp0 : (p : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hq2 : (2 : ℝ) ^ p ≤ q / 2 := by rw [pow_succ] at hq1; linarith
  set s := (q / 2) ^ (1 / (p : ℝ))
  have hs2 : 2 ≤ s := by
    have : ((2 : ℝ) ^ p) ^ (1 / (p : ℝ)) ≤ s :=
      Real.rpow_le_rpow (by positivity) hq2 (by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0,
      Real.rpow_one] at this
  have h1 : 2 * t + 1 ≤ s := by linarith
  have hspow : s ^ p = q / 2 := by
    simp only [s]
    rw [one_div, Real.rpow_inv_natCast_pow (by linarith [pow_pos (by norm_num : (0:ℝ) < 2) p]) (by omega)]
  calc (2 * t + 1) ^ p ≤ s ^ p := pow_le_pow_left₀ (by linarith) h1 p
    _ = q / 2 := hspow

lemma ball_card4 {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → Bool) (r : ℕ)
    (hr : r ≤ Fintype.card ι) :
    ((Finset.univ.filter fun ψ : ι → Bool => hammingDist ψ c ≤ r).card : ℝ) ≤
      4 ^ r * (4 / 3) ^ (Fintype.card ι - r) := by
  set k := Fintype.card ι
  let f : (ι → Bool) → ℝ := fun ψ => ∏ i, (if ψ i = c i then (3 / 4 : ℝ) else 1 / 4)
  have hsum : ∑ ψ, f ψ = 1 := by
    have := (Fintype.prod_sum (fun (i : ι) (b : Bool) => if b = c i then (3 / 4 : ℝ) else 1 / 4)).symm
    simp only [f]; rw [this]
    refine Finset.prod_eq_one fun i _ => ?_
    cases c i <;> simp <;> norm_num
  have hlow : ∀ ψ, hammingDist ψ c ≤ r → (1 / 4 : ℝ) ^ r * (3 / 4) ^ (k - r) ≤ f ψ := by
    intro ψ hψ
    simp only [f]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ψ i ≠ c i)]
    have e1 : ∏ i ∈ Finset.univ.filter (fun i => ψ i ≠ c i), (if ψ i = c i then (3 / 4 : ℝ) else 1 / 4)
        = (1 / 4) ^ hammingDist ψ c := by
      rw [Finset.prod_congr rfl (g := fun _ => (1 / 4 : ℝ)), Finset.prod_const]; rfl
      intro i hi; simp at hi; simp [hi]
    have e2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ ψ i ≠ c i), (if ψ i = c i then (3 / 4 : ℝ) else 1 / 4)
        = (3 / 4) ^ (k - hammingDist ψ c) := by
      rw [Finset.prod_congr rfl (g := fun _ => (3 / 4 : ℝ)), Finset.prod_const]
      · congr 1
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => ψ i ≠ c i)
        rw [Finset.card_univ] at this
        unfold hammingDist; omega
      intro i hi; simp at hi; simp [hi]
    rw [e1, e2]
    set d := hammingDist ψ c
    have h1 : k - d = (k - r) + (r - d) := by omega
    have h2 : (1 / 4 : ℝ) ^ r = (1 / 4) ^ d * (1 / 4) ^ (r - d) := by
      rw [← pow_add]; congr 1; omega
    rw [h1, pow_add, h2]
    have h3 : (1 / 4 : ℝ) ^ (r - d) ≤ (3 / 4) ^ (r - d) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h4 : (0 : ℝ) ≤ (1 / 4) ^ d * (3 / 4) ^ (k - r) := by positivity
    nlinarith
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ r * (3 / 4) ^ (k - r) := by positivity
  have key : ∑ _ ∈ Finset.univ.filter (fun ψ : ι → Bool => hammingDist ψ c ≤ r),
      ((1 / 4 : ℝ) ^ r * (3 / 4) ^ (k - r)) ≤ 1 := by
    calc ∑ _ ∈ Finset.univ.filter (fun ψ : ι → Bool => hammingDist ψ c ≤ r),
          ((1 / 4 : ℝ) ^ r * (3 / 4) ^ (k - r))
        ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : ι → Bool => hammingDist ψ c ≤ r), f ψ :=
          Finset.sum_le_sum fun ψ hψ => hlow ψ (by simpa using hψ)
      _ ≤ ∑ ψ, f ψ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ψ _ _ => by simp only [f]; exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num)
      _ = 1 := hsum
  rw [Finset.sum_const, nsmul_eq_mul] at key
  have e : (4 : ℝ) ^ r * (4 / 3) ^ (k - r) = 1 / ((1 / 4 : ℝ) ^ r * (3 / 4) ^ (k - r)) := by
    rw [one_div, mul_inv, ← inv_pow, ← inv_pow]; norm_num
  rw [e, le_div_iff₀ hpos]; exact key

lemma a0_eq : a0 = 1 / 2 - 3 / 4 * Real.logb 2 (4 / 3) := by
  unfold a0 h2 Real.binEntropy
  have hl2 : Real.log 2 ≠ 0 := by positivity
  rw [Real.logb]
  have e1 : Real.log ((1 / 4 : ℝ)⁻¹) = 2 * Real.log 2 := by
    rw [show ((1 / 4 : ℝ)⁻¹) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e2 : Real.log ((1 - 1 / 4 : ℝ)⁻¹) = Real.log (4 / 3) := by norm_num
  rw [e1, e2]; field_simp; ring

lemma logb43_lt : Real.logb 2 (4 / 3) < 2 / 3 := by
  rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
  have : Real.log ((4 / 3 : ℝ) ^ 3) < Real.log (2 ^ 2) := Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith

lemma a0_pos : 0 < a0 := by rw [a0_eq]; linarith [logb43_lt]

lemma logb_B (r k : ℕ) (hr : r ≤ k) :
    Real.logb 2 (4 ^ r * (4 / 3) ^ (k - r)) = 2 * r + ((k : ℝ) - r) * Real.logb 2 (4 / 3) := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Nat.cast_sub hr]
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [h4]; ring

lemma k_bound' {p : ℕ} (S : Substrate p U) (Q : Finset U) (W : Set (Fin S.N)) :
    open Classical in
    (Q.card : ℝ) - ((Finset.univ.filter fun u => S.ι u ∈ W).card : ℝ) ≤
      (Fintype.card {u // u ∈ Q ∧ S.ι u ∉ W} : ℝ) := by
  classical
  rw [Fintype.card_subtype]
  have h1 := Finset.card_filter_add_card_filter_not (s := Q) (fun u => S.ι u ∈ W)
  have h2 : (Q.filter fun u => S.ι u ∈ W).card ≤ (Finset.univ.filter fun u => S.ι u ∈ W).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h3 : (Q.filter fun u => ¬ S.ι u ∈ W).card ≤
      (Finset.univ.filter fun u => u ∈ Q ∧ S.ι u ∉ W).card := by
    apply Finset.card_le_card
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, hu⟩
  have : Q.card ≤ (Finset.univ.filter fun u => S.ι u ∈ W).card +
      (Finset.univ.filter fun u => u ∈ Q ∧ S.ι u ∉ W).card := by omega
  have : (Q.card : ℝ) ≤ ((Finset.univ.filter fun u => S.ι u ∈ W).card : ℝ) +
      ((Finset.univ.filter fun u => u ∈ Q ∧ S.ι u ∉ W).card : ℝ) := by exact_mod_cast this
  linarith


lemma cut_avg {p : ℕ} {S : Substrate p U} {Out : Type} (Pr : Protocol S Inp Out)
    (term : Fin m → U) (hterm : Function.Injective term) (enc : Fin m → Bool → Inp) (x0 : U → Inp)
    (hmeas : Pr.MeasurableTranscripts) (W : Set (Fin S.N)) :
    ((Fintype.card (U → Bool) : ℝ≥0∞))⁻¹ *
        ∑ τ : U → Bool, Pr.cutTraffic (Measure.pi fun u => κ term enc x0 u (τ u)) W =
      Pr.cutTraffic ((uniformOn Set.univ : Measure (Fin m → Bool)).map (xf term enc x0)) W := by
  classical
  unfold Protocol.cutTraffic
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hc : e ∈ S.boundary W
  · simp only [hc, if_true]; exact expLen_avg Pr term hterm enc x0 hmeas e
  · simp [hc]

lemma final_eq (p : ℕ) (hp : 1 ≤ p) (m : ℝ) (hm : 0 < m) :
    a0 / (24 * 2 ^ (1 / (p : ℝ))) * m ^ (1 + 1 / (p : ℝ)) = a0 * m / 6 * ((m / 2) ^ (1 / (p : ℝ)) / 4) := by
  rw [Real.rpow_add hm, Real.rpow_one, Real.div_rpow hm.le (by norm_num)]
  have : (0 : ℝ) < 2 ^ (1 / (p : ℝ)) := by positivity
  field_simp
  ring

end D2Aux

open SpatialHalfspace.FullLabels D2Aux in
theorem solution {p : ℕ} (hp : 1 ≤ p) {U : Type} [Fintype U] (S : Substrate p U) {Inp : Type}
    [MeasurableSpace Inp] (m : ℕ) (term : Fin m → U) (hterm : Function.Injective term)
    (enc : Fin m → Bool → Inp) (x0 : U → Inp) (Pr : Protocol S Inp (Fin m → Bool))
    (hmeas : Pr.MeasurableTranscripts)
    (hout : Measurable fun xR : (U → Inp) × Pr.Tape => Pr.rootOutput xR.1 xR.2)
    (hlegal : Pr.Legal ((uniformOn Set.univ : Measure (Fin m → Bool)).map
      fun σ => Function.extend term (fun i => enc i (σ i)) x0))
    (hrec : ENNReal.ofReal (2 / 3) ≤ ((uniformOn Set.univ : Measure (Fin m → Bool)).prod Pr.tapeLaw)
      {σR | (hammingDist σR.1
        (Pr.rootOutput (Function.extend term (fun i => enc i (σR.1 i)) x0) σR.2) : ℝ) ≤ (m : ℝ) / 8})
    (hm1 : (2 : ℝ) ^ (p + 1) ≤ m) (hm2 : 6 / a0 ≤ m) :
    ENNReal.ofReal (a0 / (24 * 2 ^ (1 / (p : ℝ))) * (m : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
      Pr.BM ((uniformOn Set.univ : Measure (Fin m → Bool)).map
        fun σ => Function.extend term (fun i => enc i (σ i)) x0) := by
  classical
  have ha0 := a0_pos
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  have ha0m : 6 ≤ a0 * m := by rw [div_le_iff₀ ha0] at hm2; linarith
  set ν := (uniformOn Set.univ : Measure (Fin m → Bool)).map (xf term enc x0) with hν
  change _ ≤ Pr.BM ν
  set Q : Finset U := Finset.univ.map ⟨term, hterm⟩ with hQ
  have hQc : (Q.card : ℝ) = m := by rw [hQ, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hκ : ∀ u b, IsProbabilityMeasure (κ term enc x0 u b) := fun u b => by unfold κ; infer_instance
  have hlegτ : ∀ τ : U → Bool, Pr.Legal (Measure.pi fun u => κ term enc x0 u (τ u)) := by
    intro τ; rw [pi_kappa term hterm]
    exact legal_dirac Pr term enc x0 hlegal (fun i => τ (term i))
  have hest : ∀ u, Measurable fun xR : (U → Inp) × Pr.Tape => est term (Pr.rootOutput xR.1 xR.2) u :=
    fun u => (measurable_of_countable (fun h : Fin m → Bool => est term h u)).comp hout
  have hravg := rec_avg Pr term hterm enc x0 hout hrec
  set t0 : ℝ := ((m : ℝ) / 2) ^ (1 / (p : ℝ)) / 4 with ht0
  have hcut : ∀ t ∈ Set.Ioc (0 : ℝ) t0, ENNReal.ofReal (a0 * m / 6) ≤ Pr.cutTraffic ν (S.ball t) := by
    intro t ht
    have hW : S.root ∈ S.ball t := by
      show S.rootDist S.root ≤ t
      simp only [Substrate.rootDist, dist_self]; exact ht.1.le
    set k := Fintype.card {u // u ∈ Q ∧ S.ι u ∉ S.ball t} with hk
    have hkb := k_bound' S Q (S.ball t)
    have htb := terminals_in_ball S t ht.1.le
    have hrad := ball_radius_bound p hp m t hm1 ht.1.le ht.2
    rw [hQc] at hkb
    have hkm : (m : ℝ) / 2 ≤ k := by linarith
    have hr8 : ((m / 8 : ℕ) : ℝ) ≤ (m : ℝ) / 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have : m / 8 * 8 ≤ m := Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hrk : m / 8 ≤ k := by
      have : ((m / 8 : ℕ) : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have h := cut_info_bound_avg S Pr (κ term enc x0) hκ hlegτ hmeas (est term) hest Q (S.ball t) hW
      (m / 8) (2 / 3) (by norm_num) hravg (4 ^ (m / 8) * (4 / 3) ^ (k - m / 8))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
      (fun c => ball_card4 c (m / 8) hrk)
    rw [cut_avg Pr term hterm enc x0 hmeas] at h
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    rw [← hk, logb_B _ _ hrk]
    have hL := logb43_lt
    have hL0 : 0 ≤ Real.logb 2 (4 / 3) := Real.logb_nonneg (by norm_num) (by norm_num)
    have hka : (k : ℝ) * a0 ≤ (k : ℝ) - (2 * ((m / 8 : ℕ) : ℝ) + ((k : ℝ) - ((m / 8 : ℕ) : ℝ)) *
        Real.logb 2 (4 / 3)) := by
      rw [a0_eq]
      have : ((m / 8 : ℕ) : ℝ) ≤ (k : ℝ) / 4 := by linarith
      nlinarith
    have : (m : ℝ) / 2 * a0 ≤ (k : ℝ) * a0 := mul_le_mul_of_nonneg_right hkm ha0.le
    nlinarith
  have hBM : ∫⁻ t in Set.Ici (0 : ℝ), Pr.cutTraffic ν (S.ball t) ≤ Pr.BM ν := by
    have := (lemma_4_2 p).2 S Pr ν
    rw [this.1]; exact this.2
  calc ENNReal.ofReal (a0 / (24 * 2 ^ (1 / (p : ℝ))) * (m : ℝ) ^ (1 + 1 / (p : ℝ)))
      = ENNReal.ofReal (a0 * m / 6 * t0) := by rw [final_eq p hp m hmpos]
    _ = ENNReal.ofReal (a0 * m / 6) * volume (Set.Ioc (0 : ℝ) t0) := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by positivity)]
    _ = ∫⁻ _ in Set.Ioc (0 : ℝ) t0, ENNReal.ofReal (a0 * m / 6) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) t0, Pr.cutTraffic ν (S.ball t) :=
        setLIntegral_mono (cutTraffic_ball_meas S Pr ν) hcut
    _ ≤ ∫⁻ t in Set.Ici (0 : ℝ), Pr.cutTraffic ν (S.ball t) :=
        lintegral_mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self)
    _ ≤ Pr.BM ν := hBM
