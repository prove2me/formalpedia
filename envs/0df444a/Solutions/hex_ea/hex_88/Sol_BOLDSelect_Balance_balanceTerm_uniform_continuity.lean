-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_uniform_continuity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:46:25.885164+00:00
-- url     : https://prove2.me/submissions/0d682636-224e-4d48-b381-fbf6b52e4e50

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance


/-- the real rate composed with `toReal` is continuous at points of the effective domain whose
parameter lies in `H_x` -/
private lemma rateI_toReal_continuousAt {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (a b : Fin M → ℝ)
    (hA2 : Assumption2 Fam a b) (x : Fin M) (v s : ℝ) (hs : s ∈ Icc (a x) (b x))
    (hd : (v, s) ∈ effDom Fam x) :
    ContinuousAt (fun q : ℝ × ℝ => (rateI Fam x q.1 q.2).toReal) (v, s) := by
  have h1 := ((hA2 x).1 s hs v hd).1
  have hne : rateI Fam x v s ∈ ({⊥, ⊤}ᶜ : Set EReal) := by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, interior_subset hd⟩
    intro h
    have := rateI_nonneg Fam x v s (hFam _ _)
    rw [h] at this
    exact absurd this (by simp)
  have h1' : ContinuousAt (fun p : ℝ × ℝ => rateI Fam x p.1 p.2) (v, s) := h1
  have hR : ContinuousAt EReal.toReal (rateI Fam x v s) :=
    EReal.continuousOn_toReal.continuousAt
      ((isOpen_compl_iff.2 (Set.toFinite _).isClosed).mem_nhds hne)
  exact ContinuousAt.comp (g := EReal.toReal) (f := fun p : ℝ × ℝ => rateI Fam x p.1 p.2)
    (x := (v, s)) hR h1'

private lemma rateE_eq_ofReal₃ {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (v s : ℝ)
    (h : (v, s) ∈ effDom Fam x) :
    rateE Fam x v s = ENNReal.ofReal (rateI Fam x v s).toReal := by
  have htop : rateI Fam x v s ≠ ⊤ := interior_subset h
  have hnn := rateI_nonneg Fam x v s (hFam _ _)
  have hbot : rateI Fam x v s ≠ ⊥ := by
    intro hb; rw [hb] at hnn; exact absurd hnn (by simp)
  obtain ⟨r, hr, hEq⟩ : ∃ r : ℝ, 0 ≤ r ∧ rateI Fam x v s = r :=
    ⟨_, EReal.toReal_nonneg hnn, (EReal.coe_toReal htop hbot).symm⟩
  unfold rateE
  rw [hEq, EReal.toReal_coe,
    show ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr], EReal.toENNReal_coe]

private lemma convex_tangent' {f : ℝ → ℝ} {S : Set ℝ} (hc : ConvexOn ℝ S f) {w v d : ℝ} (hw : w ∈ S)
    (hv : v ∈ S) (hd : HasDerivAt f d w) : f w + d * (v - w) ≤ f v := by
  rcases lt_trichotomy w v with h | h | h
  · have := hc.le_slope_of_hasDerivAt hw hv h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · subst h; simp
  · have := hc.slope_le_of_hasDerivAt hv hw h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- strictly increasing `D` makes the rate positive off the mean -/
private lemma rateI_pos_of_strict {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (t v : ℝ)
    (hint : Integrable id (Fam x t)) (hmean : ∫ s, s ∂(Fam x t) = t)
    (hdom : ∀ w ∈ uIcc t v, (w, t) ∈ effDom Fam x)
    (hS : ∀ u w, (u, t) ∈ effDom Fam x → (w, t) ∈ effDom Fam x → u < w →
      rateD Fam x u t < rateD Fam x w t) (hne : v ≠ t) :
    0 < (rateI Fam x v t).toReal := by
  have hc := rateI_toReal_convexOn Fam x t (hFam x t) (uIcc t v) (convex_uIcc t v)
    (fun w hw => interior_subset (hdom w hw))
  set m := (t + v) / 2
  have hm : m ∈ uIcc t v := by
    rcases le_total t v with h | h
    · rw [uIcc_of_le h]; constructor <;> simp only [m] <;> linarith
    · rw [uIcc_of_ge h]; constructor <;> simp only [m] <;> linarith
  have hv : v ∈ uIcc t v := right_mem_uIcc
  have htan := convex_tangent' hc hm hv
    (rateI_differentiableAt_of_mem_effDom Fam x m t (hFam x t) (hdom m hm)).hasDerivAt
  have hIm : 0 ≤ (rateI Fam x m t).toReal := EReal.toReal_nonneg (rateI_nonneg Fam x m t (hFam _ _))
  have hD0 : rateD Fam x t t = 0 := rateD_self_eq_zero Fam x t (hFam _ _) hint hmean
  have htt : (t, t) ∈ effDom Fam x := hdom t left_mem_uIcc
  change (rateI Fam x m t).toReal + rateD Fam x m t * (v - m) ≤ (rateI Fam x v t).toReal at htan
  rcases lt_or_gt_of_ne hne with h | h
  · have hDm : rateD Fam x m t < 0 := by
      rw [← hD0]; exact hS m t (hdom m hm) htt (by simp only [m]; linarith)
    have : 0 < rateD Fam x m t * (v - m) := mul_pos_of_neg_of_neg hDm (by simp only [m]; linarith)
    linarith
  · have hDm : 0 < rateD Fam x m t := by
      rw [← hD0]; exact hS t m htt (hdom m hm) (by simp only [m]; linarith)
    have : 0 < rateD Fam x m t * (v - m) := mul_pos hDm (by simp only [m]; linarith)
    linarith

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (x y : Fin M) (hxy : μ y < μ x) (hμx : μ x ∈ Ioo (a x) (b x))
    (hμy : μ y ∈ Ioo (a y) (b y)) (l0 l1 : ℝ) (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ r > 0, ∀ ε > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ),
      θ x ∈ Icc (μ x - r) (μ x + r) → θ y ∈ Icc (μ y - r) (μ y + r) →
      θ' x ∈ Icc (μ x - r) (μ x + r) → θ' y ∈ Icc (μ y - r) (μ y + r) →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' x + N' y) ∈ Icc l0 l1 →
      |(N y : ℝ) / (N x + N y) - (N' y : ℝ) / (N' x + N' y)| < η →
      |θ x - θ' x| < η → |θ y - θ' y| < η →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) ≤
        rateE Fam x (root Fam N' θ' x y) (θ' x) / rateE Fam y (root Fam N' θ' x y) (θ' y) +
          ENNReal.ofReal ε := by
  classical
  set r := min ((μ x - μ y) / 4)
    (min (min ((μ x - a x) / 2) ((b x - μ x) / 2)) (min ((μ y - a y) / 2) ((b y - μ y) / 2)))
  have hr0 : r ≤ (μ x - μ y) / 4 := min_le_left _ _
  have hr1 : r ≤ (μ x - a x) / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ (b x - μ x) / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r ≤ (μ y - a y) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r ≤ (b y - μ y) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrpos : 0 < r := lt_min (by linarith) (lt_min (lt_min (by linarith [hμx.1])
    (by linarith [hμx.2])) (lt_min (by linarith [hμy.1]) (by linarith [hμy.2])))
  refine ⟨r, hrpos, ?_⟩
  intro ε hε
  set Jx := Icc (μ x - r) (μ x + r)
  set Jy := Icc (μ y - r) (μ y + r)
  have hJx : Jx ⊆ Icc (a x) (b x) := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hJy : Jy ⊆ Icc (a y) (b y) := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hΘx : Jx ⊆ Θ x := fun v hv => (hΘ.1 x).2.2.1 (hJx hv)
  have hΘy : Jy ⊆ Θ y := fun v hv => (hΘ.1 y).2.2.1 (hJy hv)
  set lo := μ y - r
  set hi := μ x + r
  have hloΘ : lo ∈ Θ y := hΘy ⟨le_rfl, by linarith⟩
  have hhiΘ : hi ∈ Θ x := hΘx ⟨by linarith, le_rfl⟩
  have hdx : ∀ v ∈ Icc lo hi, ∀ s ∈ Jx, (v, s) ∈ effDom Fam x := by
    intro v hv s hs
    rcases le_total v s with h | h
    · exact hΘ.2.2 x y s (hΘx hs) lo hloΘ v (by rw [uIcc_comm, uIcc_of_le (by linarith [hs.1])]; exact ⟨hv.1, h⟩)
    · exact hΘ.2.2 x x s (hΘx hs) hi hhiΘ v (by rw [uIcc_of_le hs.2]; exact ⟨h, hv.2⟩)
  have hdy : ∀ v ∈ Icc lo hi, ∀ t ∈ Jy, (v, t) ∈ effDom Fam y := by
    intro v hv t ht
    rcases le_total v t with h | h
    · exact hΘ.2.2 y y t (hΘy ht) lo hloΘ v (by rw [uIcc_comm, uIcc_of_le ht.1]; exact ⟨hv.1, h⟩)
    · exact hΘ.2.2 y x t (hΘy ht) hi hhiΘ v (by rw [uIcc_of_le (by linarith [ht.2])]; exact ⟨h, hv.2⟩)
  have hsep : ∀ s ∈ Jx, ∀ t ∈ Jy, t < s := fun s hs t ht => by linarith [hs.1, ht.2]
  have hseg : ∀ s ∈ Jx, ∀ t ∈ Jy, ∀ v ∈ Icc t s, v ∈ Icc lo hi := fun s hs t ht v hv =>
    ⟨by linarith [ht.1, hv.1], by linarith [hs.2, hv.2]⟩
  set Φ : ℝ × ℝ × ℝ → ℝ → ℝ := fun p v => (1 - p.1) * rateD Fam x v p.2.1 + p.1 * rateD Fam y v p.2.2
    with hΦ
  set K : Set (ℝ × ℝ × ℝ) := Icc l0 l1 ×ˢ (Jx ×ˢ Jy)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hD0x : ∀ s ∈ Jx, rateD Fam x s s = 0 := fun s hs =>
    rateD_self_eq_zero Fam x s (hFam _ _) (hΘ.2.1 x s (hΘx hs)).1 (hΘ.2.1 x s (hΘx hs)).2
  have hD0y : ∀ t ∈ Jy, rateD Fam y t t = 0 := fun t ht =>
    rateD_self_eq_zero Fam y t (hFam _ _) (hΘ.2.1 y t (hΘy ht)).1 (hΘ.2.1 y t (hΘy ht)).2
  have hmono : ∀ p ∈ K, ∀ v w, v ∈ Icc p.2.2 p.2.1 → w ∈ Icc p.2.2 p.2.1 → v < w →
      Φ p v < Φ p w := by
    intro p hp v w hv hw hvw
    have hs := hp.2.1; have ht := hp.2.2
    have hv' := hseg _ hs _ ht v hv; have hw' := hseg _ hs _ ht w hw
    have e1 := hS x p.2.1 (hΘx hs) v w (hdx v hv' _ hs) (hdx w hw' _ hs) hvw
    have e2 := hS y p.2.2 (hΘy ht) v w (hdy v hv' _ ht) (hdy w hw' _ ht) hvw
    have h1 : 0 < 1 - p.1 := by linarith [hp.1.2]
    have h2 : 0 < p.1 := by linarith [hp.1.1]
    simp only [Φ]
    nlinarith [mul_lt_mul_of_pos_left e1 h1, mul_lt_mul_of_pos_left e2 h2]
  have hneg : ∀ p ∈ K, Φ p p.2.2 < 0 := by
    intro p hp
    have hs := hp.2.1; have ht := hp.2.2
    have hts := hsep _ hs _ ht
    have e1 := hS x p.2.1 (hΘx hs) p.2.2 p.2.1
      (hdx _ (hseg _ hs _ ht _ ⟨le_rfl, hts.le⟩) _ hs) (hdx _ (hseg _ hs _ ht _ ⟨hts.le, le_rfl⟩) _ hs) hts
    rw [hD0x _ hs] at e1
    have h1 : 0 < 1 - p.1 := by linarith [hp.1.2]
    simp only [Φ, hD0y _ ht, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg h1 e1
  have hpos : ∀ p ∈ K, 0 < Φ p p.2.1 := by
    intro p hp
    have hs := hp.2.1; have ht := hp.2.2
    have hts := hsep _ hs _ ht
    have e1 := hS y p.2.2 (hΘy ht) p.2.2 p.2.1
      (hdy _ (hseg _ hs _ ht _ ⟨le_rfl, hts.le⟩) _ ht) (hdy _ (hseg _ hs _ ht _ ⟨hts.le, le_rfl⟩) _ ht) hts
    rw [hD0y _ ht] at e1
    have h2 : 0 < p.1 := by linarith [hp.1.1]
    simp only [Φ, hD0x _ hs, mul_zero, zero_add]
    exact mul_pos h2 e1
  have hcontp : ∀ p ∈ K, ∀ v ∈ Icc lo hi, ContinuousAt (fun q => Φ q v) p := by
    intro p hp v hv
    have hx := ((hA2 x).1 p.2.1 (hJx hp.2.1) v (hdx v hv _ hp.2.1)).2
    have hy := ((hA2 y).1 p.2.2 (hJy hp.2.2) v (hdy v hv _ hp.2.2)).2
    have cx : ContinuousAt (fun q : ℝ × ℝ × ℝ => rateD Fam x v q.2.1) p :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ => rateD Fam x q.1 q.2)
        (f := fun q : ℝ × ℝ × ℝ => (v, q.2.1)) (x := p) hx (by fun_prop)
    have cy : ContinuousAt (fun q : ℝ × ℝ × ℝ => rateD Fam y v q.2.2) p :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ => rateD Fam y q.1 q.2)
        (f := fun q : ℝ × ℝ × ℝ => (v, q.2.2)) (x := p) hy (by fun_prop)
    have c1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) p := continuousAt_fst
    exact ((continuousAt_const.sub c1).mul cx).add (c1.mul cy)
  have hcontv : ∀ p ∈ K, ContinuousOn (Φ p) (Icc p.2.2 p.2.1) := by
    intro p hp v hv
    have hv' := hseg _ hp.2.1 _ hp.2.2 v hv
    have hx := ((hA2 x).1 p.2.1 (hJx hp.2.1) v (hdx v hv' _ hp.2.1)).2
    have hy := ((hA2 y).1 p.2.2 (hJy hp.2.2) v (hdy v hv' _ hp.2.2)).2
    have cx : ContinuousAt (fun w : ℝ => rateD Fam x w p.2.1) v :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ => rateD Fam x q.1 q.2)
        (f := fun w : ℝ => (w, p.2.1)) (x := v) hx (by fun_prop)
    have cy : ContinuousAt (fun w : ℝ => rateD Fam y w p.2.2) v :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ => rateD Fam y q.1 q.2)
        (f := fun w : ℝ => (w, p.2.2)) (x := v) hy (by fun_prop)
    exact ((continuousAt_const.mul cx).add (continuousAt_const.mul cy)).continuousWithinAt
  have hex : ∀ p ∈ K, ∃ v ∈ Icc p.2.2 p.2.1, Φ p v = 0 := by
    intro p hp
    have := intermediate_value_Icc (hsep _ hp.2.1 _ hp.2.2).le (hcontv p hp)
      ⟨(hneg p hp).le, (hpos p hp).le⟩
    obtain ⟨v, hv, hv0⟩ := this
    exact ⟨v, hv, hv0⟩
  set g : ℝ × ℝ × ℝ → ℝ := fun p =>
    if h : ∃ v ∈ Icc p.2.2 p.2.1, Φ p v = 0 then h.choose else 0
  have hg : ∀ p ∈ K, g p ∈ Icc p.2.2 p.2.1 ∧ Φ p (g p) = 0 := by
    intro p hp
    have h := hex p hp
    simp only [g, dif_pos h]
    exact h.choose_spec
  have huniq : ∀ p ∈ K, ∀ v ∈ Icc p.2.2 p.2.1, Φ p v = 0 → v = g p := by
    intro p hp v hv hv0
    obtain ⟨hg1, hg0⟩ := hg p hp
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono p hp v (g p) hv hg1 h; linarith
    · have := hmono p hp (g p) v hg1 hv h; linarith
  have hgint : ∀ p ∈ K, g p ∈ Ioo p.2.2 p.2.1 := by
    intro p hp
    obtain ⟨hg1, hg0⟩ := hg p hp
    refine ⟨lt_of_le_of_ne hg1.1 ?_, lt_of_le_of_ne hg1.2 ?_⟩
    · intro h; rw [← h] at hg0; linarith [hneg p hp]
    · intro h; rw [h] at hg0; linarith [hpos p hp]
  clear_value g
  -- continuity of the root map
  have hgc : ∀ p0 ∈ K, ContinuousWithinAt g K p0 := by
    intro p0 hp0
    rw [Metric.continuousWithinAt_iff]
    intro e he
    obtain ⟨hg1, hg0⟩ := hg p0 hp0
    have hgi := hgint p0 hp0
    set u0 := g p0
    set e' := min (e / 2) (min ((u0 - p0.2.2) / 2) ((p0.2.1 - u0) / 2))
    have he1 : e' ≤ e / 2 := min_le_left _ _
    have he2 : e' ≤ (u0 - p0.2.2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have he3 : e' ≤ (p0.2.1 - u0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have he' : 0 < e' := lt_min (by positivity) (lt_min (by linarith [hgi.1]) (by linarith [hgi.2]))
    have hvm : u0 - e' ∈ Icc p0.2.2 p0.2.1 := ⟨by linarith, by linarith⟩
    have hvp : u0 + e' ∈ Icc p0.2.2 p0.2.1 := ⟨by linarith, by linarith⟩
    have hneg0 : Φ p0 (u0 - e') < 0 := by
      have := hmono p0 hp0 _ _ hvm hg1 (by linarith); rwa [hg0] at this
    have hpos0 : 0 < Φ p0 (u0 + e') := by
      have := hmono p0 hp0 _ _ hg1 hvp (by linarith); rwa [hg0] at this
    have c1 := hcontp p0 hp0 _ (hseg _ hp0.2.1 _ hp0.2.2 _ hvm)
    have c2 := hcontp p0 hp0 _ (hseg _ hp0.2.1 _ hp0.2.2 _ hvp)
    have ev1 : ∀ᶠ q in 𝓝 p0, Φ q (u0 - e') < 0 := c1.eventually (gt_mem_nhds hneg0)
    have ev2 : ∀ᶠ q in 𝓝 p0, 0 < Φ q (u0 + e') := c2.eventually (lt_mem_nhds hpos0)
    obtain ⟨δ1, hδ1, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
    refine ⟨min δ1 e', lt_min hδ1 he', fun q hq hdist => ?_⟩
    obtain ⟨hq1, hq2⟩ := hball (hdist.trans_le (min_le_left _ _))
    have hd' : dist q p0 < e' := hdist.trans_le (min_le_right _ _)
    rw [Prod.dist_eq] at hd'
    have hd2 : dist q.2 p0.2 < e' := lt_of_le_of_lt (le_max_right _ _) hd'
    rw [Prod.dist_eq] at hd2
    have hs' : dist q.2.1 p0.2.1 < e' := lt_of_le_of_lt (le_max_left _ _) hd2
    have ht' : dist q.2.2 p0.2.2 < e' := lt_of_le_of_lt (le_max_right _ _) hd2
    rw [Real.dist_eq, abs_lt] at hs' ht'
    obtain ⟨hs1, hs2⟩ := hs'
    obtain ⟨ht1, ht2⟩ := ht'
    have hvm_q : u0 - e' ∈ Icc q.2.2 q.2.1 := ⟨by linarith, by linarith⟩
    have hvp_q : u0 + e' ∈ Icc q.2.2 q.2.1 := ⟨by linarith, by linarith⟩
    obtain ⟨hgq, hgq0⟩ := hg q hq
    have l1 : u0 - e' < g q := by
      by_contra hc; push Not at hc
      rcases hc.lt_or_eq with hc | hc
      · have := hmono q hq _ _ hgq hvm_q hc; linarith
      · rw [hc] at hgq0; linarith
    have l2 : g q < u0 + e' := by
      by_contra hc; push Not at hc
      rcases hc.lt_or_eq with hc | hc
      · have := hmono q hq _ _ hvp_q hgq hc; linarith
      · rw [← hc] at hgq0; linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- the real-valued term and its continuity
  set T : ℝ × ℝ × ℝ → ℝ := fun p =>
    (rateI Fam x (g p) p.2.1).toReal / (rateI Fam y (g p) p.2.2).toReal
  have hgseg : ∀ p ∈ K, g p ∈ Icc lo hi := fun p hp =>
    hseg _ hp.2.1 _ hp.2.2 _ (hg p hp).1
  have hden : ∀ p ∈ K, 0 < (rateI Fam y (g p) p.2.2).toReal := by
    intro p hp
    have ht := hp.2.2
    refine rateI_pos_of_strict Fam hFam y p.2.2 (g p) (hΘ.2.1 y _ (hΘy ht)).1
      (hΘ.2.1 y _ (hΘy ht)).2 (fun w hw => hdy w ?_ _ ht)
      (fun u w hu hw huw => hS y p.2.2 (hΘy ht) u w hu hw huw) (hgint p hp).1.ne'
    rw [uIcc_of_le (hgint p hp).1.le] at hw
    exact hseg _ hp.2.1 _ ht w ⟨hw.1, hw.2.trans (hg p hp).1.2⟩
  have hTc : ContinuousOn T K := by
    intro p hp
    have hnum : ContinuousWithinAt (fun q => (rateI Fam x (g q) q.2.1).toReal) K p := by
      have h1 := rateI_toReal_continuousAt Fam hFam a b hA2 x (g p) p.2.1 (hJx hp.2.1)
        (hdx _ (hgseg p hp) _ hp.2.1)
      have h2 : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ => (g q, q.2.1)) K p :=
        (hgc p hp).prodMk (Continuous.continuousWithinAt (by fun_prop : Continuous (fun q : ℝ × ℝ × ℝ => q.2.1)))
      exact ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × ℝ × ℝ => (g q, q.2.1)) h1 h2
    have hden' : ContinuousWithinAt (fun q => (rateI Fam y (g q) q.2.2).toReal) K p := by
      have h1 := rateI_toReal_continuousAt Fam hFam a b hA2 y (g p) p.2.2 (hJy hp.2.2)
        (hdy _ (hgseg p hp) _ hp.2.2)
      have h2 : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ => (g q, q.2.2)) K p :=
        (hgc p hp).prodMk (Continuous.continuousWithinAt (by fun_prop : Continuous (fun q : ℝ × ℝ × ℝ => q.2.2)))
      exact ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × ℝ × ℝ => (g q, q.2.2)) h1 h2
    exact hnum.div hden' (hden p hp).ne'
  obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hTc) ε hε
  refine ⟨η, hη, ?_⟩
  -- relating `root` to `g`
  have hterm : ∀ (N : Fin M → ℕ) (θ : Fin M → ℝ), θ x ∈ Jx → θ y ∈ Jy →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) =
        ENNReal.ofReal (T ((N y : ℝ) / (N x + N y), θ x, θ y)) := by
    intro N θ hx hy hl
    set p : ℝ × ℝ × ℝ := ((N y : ℝ) / (N x + N y), θ x, θ y)
    have hp : p ∈ K := ⟨hl, hx, hy⟩
    have hseg' : uIcc (θ x) (θ y) = Icc (θ y) (θ x) := uIcc_of_ge (hsep _ hx _ hy).le
    obtain ⟨hix, hmx⟩ := hΘ.2.1 x _ (hΘx hx)
    obtain ⟨hiy, hmy⟩ := hΘ.2.1 y _ (hΘy hy)
    obtain ⟨hu, he⟩ := root_spec Fam N θ x y (hFam _ _) hix hmx (hFam _ _) hiy hmy
      (fun u hu => hdx u (hseg _ hx _ hy u (hseg' ▸ hu)) _ hx)
      (fun u hu => hdy u (hseg _ hx _ hy u (hseg' ▸ hu)) _ hy)
    rw [hseg'] at hu
    have hNpos : (0 : ℝ) < N x + N y := by
      by_contra hc; push Not at hc
      have h0 : (N x : ℝ) + N y = 0 := le_antisymm hc (by positivity)
      have : (N y : ℝ) / (N x + N y) = 0 := by rw [h0, div_zero]
      linarith [hl.1]
    have hΦ0 : Φ p (root Fam N θ x y) = 0 := by
      simp only [Φ, p]
      rw [one_sub_div hNpos.ne', add_sub_cancel_right]
      field_simp
      linarith
    have heq : root Fam N θ x y = g p := huniq p hp _ hu hΦ0
    rw [heq, rateE_eq_ofReal₃ Fam hFam x _ _ (hdx _ (hgseg p hp) _ hx),
      rateE_eq_ofReal₃ Fam hFam y _ _ (hdy _ (hgseg p hp) _ hy),
      ← ENNReal.ofReal_div_of_pos (hden p hp)]
  intro N N' θ θ' h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [hterm N θ h1 h2 h5, hterm N' θ' h3 h4 h6]
  have hp : ((N y : ℝ) / (N x + N y), θ x, θ y) ∈ K := ⟨h5, h1, h2⟩
  have hp' : ((N' y : ℝ) / (N' x + N' y), θ' x, θ' y) ∈ K := ⟨h6, h3, h4⟩
  have hd : dist ((N y : ℝ) / (N x + N y), θ x, θ y) ((N' y : ℝ) / (N' x + N' y), θ' x, θ' y) < η := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h7 (max_lt h8 h9)
  have := hU _ hp _ hp' hd
  rw [Real.dist_eq] at this
  have hT' : 0 ≤ T ((N' y : ℝ) / (N' x + N' y), θ' x, θ' y) :=
    div_nonneg (EReal.toReal_nonneg (rateI_nonneg Fam x _ _ (hFam _ _)))
      (EReal.toReal_nonneg (rateI_nonneg Fam y _ _ (hFam _ _)))
  rw [← ENNReal.ofReal_add hT' hε.le]
  apply ENNReal.ofReal_le_ofReal
  linarith [le_abs_self (T ((N y : ℝ) / (N x + N y), θ x, θ y) -
    T ((N' y : ℝ) / (N' x + N' y), θ' x, θ' y))]

