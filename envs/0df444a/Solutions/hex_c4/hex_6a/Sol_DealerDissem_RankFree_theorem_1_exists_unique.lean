-- Prove2me | solution 1 for DealerDissem.RankFree.theorem_1_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:54:02.29802+00:00
-- url     : https://prove2.me/submissions/961f9d87-c439-44ac-9014-57d82a5ad231

import Mathlib
import Definitions.hex_47.hex_df.Def_DealerDissem_RankFree_Model

open MeasureTheory DealerDissem.RankFree

lemma psc_survival_nonneg (μ : Measure ℝ) (ω : ℝ) : 0 ≤ survival μ ω := ENNReal.toReal_nonneg

lemma psc_survival_le_one (μ : Measure ℝ) (hμ : IsDemandDist μ) (ω : ℝ) : survival μ ω ≤ 1 := by
  have := hμ.prob
  unfold survival
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma psc_survival_anti (μ : Measure ℝ) (hμ : IsDemandDist μ) {a b : ℝ} (hab : a ≤ b) :
    survival μ b ≤ survival μ a := by
  have := hμ.prob
  unfold survival
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.mpr hab))

/-- `H(ω) = μ([ω, ∞))` is upper semicontinuous (left-continuous and antitone). -/
lemma psc_survival_usc (μ : Measure ℝ) (hμ : IsDemandDist μ) :
    UpperSemicontinuous (survival μ) := by
  have := hμ.prob
  intro x c hc
  set s : ℕ → Set ℝ := fun n => Set.Ici (x - 1 / ((n : ℝ) + 1)) with hs
  have hanti : Antitone s := by
    intro m n hmn
    apply Set.Ici_subset_Ici.mpr
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hmn 1
    linarith
  have hinter : (⋂ n, s n) = Set.Ici x := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Ici, hs]
    constructor
    · intro h
      by_contra hz
      rw [not_le] at hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      linarith [h n]
    · intro h n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hlim := hanti.measure_iInter (μ := μ) (fun n => measurableSet_Ici.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  have hc' : μ (Set.Ici x) < ENNReal.ofReal c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 hc
  rw [hlim, iInf_lt_iff] at hc'
  obtain ⟨n, hn⟩ := hc'
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hmem : Set.Ioi (x - 1 / ((n : ℝ) + 1)) ∈ nhds x := Ioi_mem_nhds (by linarith)
  filter_upwards [hmem] with z hz
  unfold survival
  apply ENNReal.toReal_lt_of_lt_ofReal
  exact lt_of_le_of_lt (measure_mono (Set.Ici_subset_Ici.mpr (le_of_lt hz))) hn

lemma psc_obj_nonneg (P : Params) (μ : Measure ℝ) {β : ℝ → ℝ} (hβ : InFPlus β)
    {y ω : ℝ} (hω : ω ∈ Set.Icc 0 y) : 0 ≤ objective P μ β y ω := by
  unfold objective
  have := hβ.2.2.2 (y - ω) (by linarith [hω.2])
  exact mul_nonneg (mul_nonneg P.hq0.le (psc_survival_nonneg μ ω)) (by linarith [hω.1])

lemma psc_obj_usc (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β : ℝ → ℝ}
    (hβ : InFPlus β) (y : ℝ) :
    UpperSemicontinuousOn (objective P μ β y) (Set.Icc 0 y) := by
  have hq0 := P.hq0
  set g : ℝ → ℝ := fun ω => ω + β (y - ω) with hg
  have hgc : ContinuousOn g (Set.Icc 0 y) := by
    apply continuousOn_id.add
    apply hβ.2.1.comp (continuousOn_const.sub continuousOn_id)
    intro ω hω
    show (0 : ℝ) ≤ y - ω
    linarith [hω.2]
  intro x hx c hc
  set a := survival μ x
  set b := g x
  have hb : 0 ≤ b := by
    have := hβ.2.2.2 (y - x) (by linarith [hx.2])
    simp only [b, hg]; linarith [hx.1]
  have hfx : objective P μ β y x = P.q * a * b := rfl
  rw [hfx] at hc
  set ε := (c - P.q * a * b) / (P.q * (b + 2)) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  set η := min ε 1
  have hη : 0 < η := lt_min hεpos one_pos
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  have h1 : ∀ᶠ z in nhdsWithin x (Set.Icc 0 y), survival μ z < a + η :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (psc_survival_usc μ hμ x (a + η) (by linarith))
  have h2 : ∀ᶠ z in nhdsWithin x (Set.Icc 0 y), g z ∈ Set.Ioo (b - η) (b + η) :=
    (hgc x hx).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h1, h2] with z hz1 hz2
  have hH0 := psc_survival_nonneg μ z
  have hH1 := psc_survival_le_one μ hμ z
  have hgz : g z < b + η := hz2.2
  have e1 : survival μ z * g z ≤ survival μ z * (b + η) :=
    mul_le_mul_of_nonneg_left hgz.le hH0
  have e2 : survival μ z * b ≤ (a + η) * b := mul_le_mul_of_nonneg_right hz1.le hb
  have e3 : survival μ z * η ≤ η := by nlinarith
  have e4 : survival μ z * g z ≤ a * b + η * (b + 1) := by nlinarith
  have e5 : P.q * (η * (b + 1)) < c - P.q * a * b := by
    have : P.q * (ε * (b + 2)) = c - P.q * a * b := by
      rw [hε]; field_simp
    have h6 : η * (b + 1) < ε * (b + 2) := by nlinarith
    nlinarith
  show P.q * survival μ z * g z < c
  nlinarith

lemma psc_attain (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β : ℝ → ℝ}
    (hβ : InFPlus β) {y : ℝ} (hy : 0 ≤ y) :
    ∃ ω ∈ Set.Icc 0 y, IsMaxOn (objective P μ β y) (Set.Icc 0 y) ω :=
  (psc_obj_usc P μ hμ hβ y).exists_isMaxOn (Set.nonempty_Icc.2 hy) isCompact_Icc

lemma psc_psi_eq (P : Params) (μ : Measure ℝ) {β : ℝ → ℝ} {y ω : ℝ}
    (hω : ω ∈ Set.Icc 0 y) (hmax : IsMaxOn (objective P μ β y) (Set.Icc 0 y) ω) :
    Psi P μ β y = objective P μ β y ω := by
  unfold Psi
  apply IsGreatest.csSup_eq
  refine ⟨Set.mem_image_of_mem _ hω, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hmax hz

lemma psc_le_psi (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β : ℝ → ℝ}
    (hβ : InFPlus β) {y ω : ℝ} (hω : ω ∈ Set.Icc 0 y) :
    objective P μ β y ω ≤ Psi P μ β y := by
  obtain ⟨ω', hω', hmax⟩ := psc_attain P μ hμ hβ (hω.1.trans hω.2)
  rw [psc_psi_eq P μ hω' hmax]
  exact hmax hω

/-- One-sided modulus of continuity of `Ψβ`, from a modulus of `β` on `[0, K]`. -/
lemma psc_one_side (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β : ℝ → ℝ}
    (hβ : InFPlus β) {K ε δ : ℝ}
    (hmod : ∀ a ∈ Set.Icc 0 K, ∀ b ∈ Set.Icc 0 K, dist a b < δ → dist (β a) (β b) < ε)
    {y y' : ℝ} (hy : y ∈ Set.Icc 0 K) (hy' : y' ∈ Set.Icc 0 K) (hd : |y - y'| < δ) :
    Psi P μ β y ≤ Psi P μ β y' + P.q * (ε + |y - y'|) := by
  have hq0 := P.hq0
  obtain ⟨ω, hω, hmax⟩ := psc_attain P μ hμ hβ hy.1
  rw [psc_psi_eq P μ hω hmax]
  have hH0 := psc_survival_nonneg μ ω
  have hH1 := psc_survival_le_one μ hμ ω
  rcases le_or_gt ω y' with hle | hlt
  · have hle' := psc_le_psi P μ hμ hβ (show ω ∈ Set.Icc 0 y' from ⟨hω.1, hle⟩)
    have hm := hmod (y - ω) ⟨by linarith [hω.2], by linarith [hy.2, hω.1]⟩
      (y' - ω) ⟨by linarith, by linarith [hy'.2, hω.1]⟩
      (by rw [Real.dist_eq]; ring_nf; ring_nf at hd; simpa [abs_sub_comm] using hd)
    rw [Real.dist_eq] at hm
    have hb : β (y - ω) - β (y' - ω) ≤ ε := (le_abs_self _).trans hm.le
    have hεn : 0 ≤ ε := (abs_nonneg _).trans hm.le
    unfold objective at hle' ⊢
    have : P.q * survival μ ω * (β (y - ω) - β (y' - ω)) ≤ P.q * ε := by
      calc P.q * survival μ ω * (β (y - ω) - β (y' - ω)) ≤ P.q * survival μ ω * ε :=
            mul_le_mul_of_nonneg_left hb (mul_nonneg hq0.le hH0)
        _ ≤ P.q * ε := by
          have := mul_le_mul_of_nonneg_right hH1 hεn
          nlinarith
    nlinarith [abs_nonneg (y - y'), mul_nonneg hq0.le (abs_nonneg (y - y'))]
  · have hle' := psc_le_psi P μ hμ hβ (show y' ∈ Set.Icc 0 y' from ⟨hy'.1, le_rfl⟩)
    have hm := hmod (y - ω) ⟨by linarith [hω.2], by linarith [hy.2, hω.1]⟩
      0 ⟨le_rfl, by linarith [hy.1, hy.2]⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hω.2])]
          linarith [le_abs_self (y - y')])
    rw [Real.dist_eq, hβ.2.2.1, sub_zero] at hm
    have hb : β (y - ω) ≤ ε := (le_abs_self _).trans hm.le
    have hεn : 0 ≤ ε := (abs_nonneg _).trans hm.le
    have hHa := psc_survival_anti μ hμ hlt.le
    unfold objective at hle' ⊢
    rw [sub_self, hβ.2.2.1, add_zero] at hle'
    have hωy : ω ≤ y' + |y - y'| := by linarith [le_abs_self (y - y'), hω.2]
    have e1 : survival μ ω * (ω + β (y - ω)) ≤ survival μ ω * (y' + (|y - y'| + ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hH0
    have e2 : survival μ ω * y' ≤ survival μ y' * y' := mul_le_mul_of_nonneg_right hHa hy'.1
    have e3 : survival μ ω * (|y - y'| + ε) ≤ |y - y'| + ε := by
      nlinarith [abs_nonneg (y - y')]
    have e4 : survival μ ω * (ω + β (y - ω)) ≤ survival μ y' * y' + (ε + |y - y'|) := by
      nlinarith
    have := mul_le_mul_of_nonneg_left e4 hq0.le
    nlinarith

lemma psc_cont (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β : ℝ → ℝ}
    (hβ : InFPlus β) : ContinuousOn (Psi P μ β) (Set.Ici 0) := by
  have hq0 := P.hq0
  have hq1 := P.hq1
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  have hy₀' : (0 : ℝ) ≤ y₀ := hy₀
  have huc : UniformContinuousOn β (Set.Icc 0 (y₀ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hβ.2.1.mono (fun z hz => (show (0 : ℝ) ≤ z from hz.1)))
  obtain ⟨δ₁, hδ₁, hmod⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 3) (by linarith)
  refine ⟨min δ₁ (min 1 (ε / 3)), lt_min hδ₁ (lt_min one_pos (by linarith)), ?_⟩
  intro y hy hdist
  have hy' : (0 : ℝ) ≤ y := hy
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |y - y₀| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : |y - y₀| < 1 := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : |y - y₀| < ε / 3 := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
  have hyK : y ∈ Set.Icc 0 (y₀ + 1) := ⟨hy', by linarith [le_abs_self (y - y₀)]⟩
  have hy₀K : y₀ ∈ Set.Icc 0 (y₀ + 1) := ⟨hy₀', by linarith⟩
  have a1 := psc_one_side P μ hμ hβ hmod hyK hy₀K hd1
  have a2 := psc_one_side P μ hμ hβ hmod hy₀K hyK (by rwa [abs_sub_comm])
  rw [abs_sub_comm y₀ y] at a2
  have h3 : P.q * (ε / 3 + |y - y₀|) < ε := by
    have : ε / 3 + |y - y₀| < ε := by linarith
    nlinarith [abs_nonneg (y - y₀)]
  rw [abs_lt]
  constructor <;> linarith

lemma psc_maps (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β : ℝ → ℝ}
    (hβ : InFPlus β) : InFPlus (Psi P μ β) := by
  have := hμ.prob
  have hq0 := P.hq0
  obtain ⟨B, hB⟩ := hβ.1
  have hnn : ∀ y, 0 ≤ y → 0 ≤ Psi P μ β y := fun y hy =>
    (psc_obj_nonneg P μ hβ (show (0 : ℝ) ∈ Set.Icc 0 y from ⟨le_rfl, hy⟩)).trans
      (psc_le_psi P μ hμ hβ ⟨le_rfl, hy⟩)
  have hae : 0 ≤ᵐ[μ] (id : ℝ → ℝ) := by
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun z hz => ?_) hμ.nonneg
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, id, not_le] at hz
    exact hz
  set M := ∫ z, id z ∂μ
  have hmarkov : ∀ ω, ω * survival μ ω ≤ M := fun ω =>
    mul_meas_ge_le_integral_of_nonneg hae hμ.mean ω
  refine ⟨⟨P.q * (M + B), fun y hy => ?_⟩, psc_cont P μ hμ hβ, ?_, hnn⟩
  · rw [abs_of_nonneg (hnn y hy)]
    obtain ⟨ω, hω, hmax⟩ := psc_attain P μ hμ hβ hy
    rw [psc_psi_eq P μ hω hmax]
    unfold objective
    have hH0 := psc_survival_nonneg μ ω
    have hH1 := psc_survival_le_one μ hμ ω
    have hb := (abs_le.1 (hB (y - ω) (by linarith [hω.2]))).2
    have hb0 := hβ.2.2.2 (y - ω) (by linarith [hω.2])
    have e1 : survival μ ω * β (y - ω) ≤ B := by nlinarith
    have e2 := hmarkov ω
    nlinarith
  · unfold Psi
    rw [Set.Icc_self, Set.image_singleton, csSup_singleton]
    unfold objective
    rw [sub_self, hβ.2.2.1]
    ring

lemma psc_contract (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β₁ β₂ : ℝ → ℝ}
    (h₁ : InFPlus β₁) (h₂ : InFPlus β₂) {C : ℝ} (hC : ∀ y, 0 ≤ y → |β₁ y - β₂ y| ≤ C)
    {y : ℝ} (hy : 0 ≤ y) : Psi P μ β₁ y ≤ Psi P μ β₂ y + P.q * C := by
  have hq0 := P.hq0
  obtain ⟨ω, hω, hmax⟩ := psc_attain P μ hμ h₁ hy
  rw [psc_psi_eq P μ hω hmax]
  have hle := psc_le_psi P μ hμ h₂ hω
  have hH0 := psc_survival_nonneg μ ω
  have hH1 := psc_survival_le_one μ hμ ω
  have hc := (abs_le.1 (hC (y - ω) (by linarith [hω.2]))).2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  unfold objective at hle ⊢
  have e1 : survival μ ω * (β₁ (y - ω) - β₂ (y - ω)) ≤ C := by nlinarith
  have := mul_le_mul_of_nonneg_left e1 hq0.le
  nlinarith

theorem psc_main (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) :
    (∀ β : ℝ → ℝ, InFPlus β →
        (∀ y, 0 ≤ y → ∃ ω ∈ Set.Icc 0 y, Psi P μ β y = objective P μ β y ω) ∧
        InFPlus (Psi P μ β)) ∧
    (∀ β₁ β₂ : ℝ → ℝ, InFPlus β₁ → InFPlus β₂ → ∀ C : ℝ,
        (∀ y, 0 ≤ y → |β₁ y - β₂ y| ≤ C) →
        ∀ y, 0 ≤ y → |Psi P μ β₁ y - Psi P μ β₂ y| ≤ P.q * C) := by
  refine ⟨fun β hβ => ⟨fun y hy => ?_, psc_maps P μ hμ hβ⟩, fun β₁ β₂ h₁ h₂ C hC y hy => ?_⟩
  · obtain ⟨ω, hω, hmax⟩ := psc_attain P μ hμ hβ hy
    exact ⟨ω, hω, psc_psi_eq P μ hω hmax⟩
  · have a1 := psc_contract P μ hμ h₁ h₂ hC hy
    have a2 := psc_contract P μ hμ h₂ h₁ (fun z hz => by rw [abs_sub_comm]; exact hC z hz) hy
    rw [abs_le]
    constructor <;> linarith

lemma eu_nonneg_of_solves (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {Ω : ℝ → ℝ}
    (hb : BoundedOnNonneg Ω) (hc : ContinuousOn Ω (Set.Ici 0)) (hΩ : SolvesCollected P μ Ω) :
    InFPlus Ω := by
  obtain ⟨C, hC⟩ := hb
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  refine ⟨⟨C, hC⟩, hc, hΩ.1, fun y hy => ?_⟩
  rcases hy.eq_or_lt with h | h
  · rw [← h, hΩ.1]
  · rw [hΩ.2 y h]
    have hbdd : BddAbove (objective P μ Ω y '' Set.Icc 0 y) := by
      refine ⟨P.q * (y + C), ?_⟩
      rintro _ ⟨ω, hω, rfl⟩
      have h1 := psc_survival_nonneg μ ω
      have h2 := psc_survival_le_one μ hμ ω
      have h3 := abs_le.mp (hC (y - ω) (by linarith [hω.2]))
      have h4 : survival μ ω * (ω + Ω (y - ω)) ≤ y + C := by
        rcases le_total 0 (ω + Ω (y - ω)) with ha | ha
        · nlinarith [hω.2]
        · nlinarith
      unfold objective
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 P.hq0.le
    refine le_trans ?_ (le_csSup hbdd ⟨y, ⟨h.le, le_rfl⟩, rfl⟩)
    unfold objective
    rw [sub_self, hΩ.1, add_zero]
    exact mul_nonneg (mul_nonneg P.hq0.le (psc_survival_nonneg μ y)) h.le

lemma eu_fixed (P : Params) (μ : Measure ℝ) {Ω : ℝ → ℝ} (hΩ : SolvesCollected P μ Ω) :
    ∀ y, 0 ≤ y → Psi P μ Ω y = Ω y := by
  intro y hy
  rcases hy.eq_or_lt with h | h
  · subst h
    simp [Psi, objective, hΩ.1]
  · exact (hΩ.2 y h).symm

open scoped BoundedContinuousFunction

noncomputable def euExt (f : Set.Ici (0:ℝ) →ᵇ ℝ) : ℝ → ℝ :=
  fun y => f ⟨max y 0, Set.mem_Ici.mpr (le_max_right _ _)⟩

lemma euExt_eq (f : Set.Ici (0:ℝ) →ᵇ ℝ) {y : ℝ} (hy : 0 ≤ y) : euExt f y = f ⟨y, hy⟩ := by
  show f _ = f _
  congr 1
  exact Subtype.ext (show max y 0 = y from max_eq_left hy)

def euX : Set (Set.Ici (0:ℝ) →ᵇ ℝ) := {f | f ⟨0, Set.mem_Ici.mpr le_rfl⟩ = 0 ∧ ∀ x, 0 ≤ f x}

lemma euX_closed : IsClosed euX := by
  have : euX = {f | f ⟨0, Set.mem_Ici.mpr le_rfl⟩ = 0} ∩ ⋂ x, {f : Set.Ici (0:ℝ) →ᵇ ℝ | 0 ≤ f x} := by
    ext f; simp [euX]
  rw [this]
  exact (isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_iInter fun x => isClosed_le continuous_const (continuous_eval_const _))

lemma euExt_inF (f : Set.Ici (0:ℝ) →ᵇ ℝ) (hf : f ∈ euX) : InFPlus (euExt f) := by
  refine ⟨⟨‖f‖, fun y _ => ?_⟩, ?_, ?_, fun y _ => hf.2 _⟩
  · have := f.norm_coe_le_norm ⟨max y 0, Set.mem_Ici.mpr (le_max_right _ _)⟩
    rwa [Real.norm_eq_abs] at this
  · exact (f.continuous.comp
      (Continuous.subtype_mk (continuous_id.max continuous_const) _)).continuousOn
  · rw [euExt_eq f le_rfl]; exact hf.1

noncomputable def euT (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (f : euX) :
    Set.Ici (0:ℝ) →ᵇ ℝ where
  toFun := fun x => Psi P μ (euExt f.1) x.1
  continuous_toFun := ((psc_main P μ hμ).1 _ (euExt_inF f.1 f.2)).2.2.1.domRestrict
  map_bounded' := by
    obtain ⟨C, hC⟩ := ((psc_main P μ hμ).1 _ (euExt_inF f.1 f.2)).2.1
    refine ⟨2 * C, fun x y => ?_⟩
    have h1 := abs_le.mp (hC x x.2)
    have h2 := abs_le.mp (hC y y.2)
    show |Psi P μ (euExt f.1) x.1 - Psi P μ (euExt f.1) y.1| ≤ 2 * C
    rw [abs_le]
    constructor <;> linarith

lemma euT_mem (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (f : euX) :
    euT P μ hμ f ∈ euX := by
  have h := ((psc_main P μ hμ).1 _ (euExt_inF f.1 f.2)).2
  exact ⟨h.2.2.1, fun x => h.2.2.2 x x.2⟩

noncomputable def euT' (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (f : euX) : euX :=
  ⟨euT P μ hμ f, euT_mem P μ hμ f⟩

lemma euT'_contr (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) :
    ContractingWith (⟨P.q, P.hq0.le⟩ : NNReal) (euT' P μ hμ) := by
  refine ⟨NNReal.coe_lt_coe.mp P.hq1, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (BoundedContinuousFunction.dist_le (mul_nonneg P.hq0.le dist_nonneg)).2 fun x => ?_
  have hb : ∀ y, 0 ≤ y → |euExt f.1 y - euExt g.1 y| ≤ dist f.1 g.1 := by
    intro y hy
    rw [euExt_eq _ hy, euExt_eq _ hy, ← Real.dist_eq]
    exact f.1.dist_coe_le_dist _
  rw [Real.dist_eq]
  exact (psc_main P μ hμ).2 _ _ (euExt_inF f.1 f.2) (euExt_inF g.1 g.2) _ hb x x.2

theorem solution (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) :
    (∃ Ω : ℝ → ℝ, BoundedOnNonneg Ω ∧ ContinuousOn Ω (Set.Ici 0) ∧ SolvesCollected P μ Ω) ∧
    ∀ Ω₁ Ω₂ : ℝ → ℝ,
      BoundedOnNonneg Ω₁ → ContinuousOn Ω₁ (Set.Ici 0) → SolvesCollected P μ Ω₁ →
      BoundedOnNonneg Ω₂ → ContinuousOn Ω₂ (Set.Ici 0) → SolvesCollected P μ Ω₂ →
      Set.EqOn Ω₁ Ω₂ (Set.Ici 0) := by
  constructor
  · have : CompleteSpace euX := euX_closed.completeSpace_coe
    have : Nonempty euX := ⟨⟨0, by simp [euX]⟩⟩
    set F := ContractingWith.fixedPoint _ (euT'_contr P μ hμ)
    have hfix : euT' P μ hμ F = F := ContractingWith.fixedPoint_isFixedPt (euT'_contr P μ hμ)
    have hin := euExt_inF F.1 F.2
    refine ⟨euExt F.1, hin.1, hin.2.1, hin.2.2.1, fun y hy => ?_⟩
    calc euExt F.1 y = F.1 ⟨y, hy.le⟩ := euExt_eq _ hy.le
      _ = (euT' P μ hμ F).1 ⟨y, hy.le⟩ := by rw [hfix]
      _ = Psi P μ (euExt F.1) y := rfl
  · intro Ω₁ Ω₂ hb₁ hc₁ hs₁ hb₂ hc₂ hs₂
    have i₁ := eu_nonneg_of_solves P μ hμ hb₁ hc₁ hs₁
    have i₂ := eu_nonneg_of_solves P μ hμ hb₂ hc₂ hs₂
    obtain ⟨C₁, hC₁⟩ := hb₁
    obtain ⟨C₂, hC₂⟩ := hb₂
    set D := sSup ((fun y => |Ω₁ y - Ω₂ y|) '' Set.Ici 0)
    have hbdd : BddAbove ((fun y => |Ω₁ y - Ω₂ y|) '' Set.Ici 0) := by
      refine ⟨C₁ + C₂, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (abs_sub _ _).trans (add_le_add (hC₁ y hy) (hC₂ y hy))
    have hle : ∀ y, 0 ≤ y → |Ω₁ y - Ω₂ y| ≤ D := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
    have hq : ∀ y, 0 ≤ y → |Ω₁ y - Ω₂ y| ≤ P.q * D := by
      intro y hy
      have := (psc_main P μ hμ).2 Ω₁ Ω₂ i₁ i₂ D hle y hy
      rwa [eu_fixed P μ hs₁ y hy, eu_fixed P μ hs₂ y hy] at this
    have hD : D ≤ P.q * D :=
      csSup_le ⟨_, 0, Set.mem_Ici.mpr le_rfl, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hq y hy)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hle 0 le_rfl)
    have hD' : D ≤ 0 := by nlinarith [P.hq1]
    intro y hy
    have := hle y hy
    have := abs_nonneg (Ω₁ y - Ω₂ y)
    have : |Ω₁ y - Ω₂ y| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
