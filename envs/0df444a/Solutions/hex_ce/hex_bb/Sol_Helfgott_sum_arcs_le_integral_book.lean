-- Prove2me | solution 1 for Helfgott.sum_arcs_le_integral_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T12:07:46.498435+00:00
-- url     : https://prove2.me/submissions/bd70f84d-2100-4b44-b4fe-e8dca87b24f1

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

lemma two_le_qt_b {q : ℕ} (hq : 1 ≤ q) : 2 ≤ qt q := by
  unfold qt
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    omega
  · omega

/-- `w_q + w_{q'} ≤ D/(qq')`，`D = 2` 当且仅当 `q, q'` 都是偶数，否则 `D = 1`。 -/
theorem wrad_add_le_b {δ₀ Q x : ℝ} (hx : 0 < x) (hδ : 0 < δ₀) (hQ : 0 < Q)
    (hQx : δ₀ * Q ^ 2 ≤ x / 2) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (qt q : ℝ) ≤ 2 * Q) (hqQ' : (qt q' : ℝ) ≤ 2 * Q) :
    wrad δ₀ Q x q + wrad δ₀ Q x q' ≤ (if Even q ∧ Even q' then 2 else 1) / (q * q') := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hk : δ₀ * Q / x ≤ 1 / (2 * Q) := by
    rw [div_le_div_iff₀ hx (by positivity)]; nlinarith
  have hw : ∀ p : ℕ, 1 ≤ p → wrad δ₀ Q x p ≤ 1 / (2 * Q * qt p) := by
    intro p hp
    have hp2 : (0 : ℝ) < qt p := by have := two_le_qt_b hp; exact_mod_cast (by omega : 0 < qt p)
    unfold wrad
    rw [show δ₀ * Q / (qt p * x) = δ₀ * Q / x / qt p by field_simp]
    calc δ₀ * Q / x / qt p ≤ 1 / (2 * Q) / qt p := by gcongr
      _ = 1 / (2 * Q * qt p) := by field_simp
  refine (add_le_add (hw q hq) (hw q' hq')).trans ?_
  unfold qt at hqQ hqQ' ⊢
  by_cases he : Even q <;> by_cases he' : Even q' <;>
    simp only [he, he', ite_true, ite_false, and_self, and_true, and_false] at hqQ hqQ' ⊢ <;>
    push_cast at hqQ hqQ' ⊢ <;>
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)] <;>
    nlinarith [mul_pos hqr hqr', mul_pos (mul_pos hqr hqr') hQ]

/-- 圆心不同：`b/q = b'/q'` 且 `b < q`、`b' < q'`、分别互素 ⇒ `q = q'` 且 `b = b'`。 -/
lemma center_inj_b {q b q' b' : ℕ} (hbq : b < q) (hbq' : b' < q')
    (hbc : Nat.Coprime b q) (hbc' : Nat.Coprime b' q')
    (h : ((b : ℝ) / (q : ℝ)) = ((b' : ℝ) / (q' : ℝ))) : q = q' ∧ b = b' := by
  have hq0 : q ≠ 0 := by rintro rfl; omega
  have hq0' : q' ≠ 0 := by rintro rfl; omega
  have hcross : b * q' = b' * q := by
    have hh := h
    rw [div_eq_div_iff (ne_of_gt (by positivity : (0:ℝ) < q))
      (ne_of_gt (by positivity : (0:ℝ) < q'))] at hh
    exact_mod_cast hh
  have hd1 : b ∣ b' * q := ⟨q', by rw [hcross]⟩
  have hb1 : b ∣ b' := Nat.Coprime.dvd_of_dvd_mul_right hbc hd1
  have hd2 : b' ∣ b * q' := ⟨q, by rw [← hcross]⟩
  have hb2 : b' ∣ b := Nat.Coprime.dvd_of_dvd_mul_right hbc' hd2
  have hbb : b = b' := Nat.dvd_antisymm hb1 hb2
  subst hbb
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    have hq1 : q = 1 := (Nat.coprime_zero_left q).1 (by simpa using hbc)
    have hq1' : q' = 1 := (Nat.coprime_zero_left q').1 (by simpa using hbc')
    subst hq1 hq1'
    exact ⟨rfl, rfl⟩
  · have hqeq : q = q' := by
      have : b * q' = b * q := hcross
      exact (Nat.eq_of_mul_eq_mul_left hbpos this).symm
    subst hqeq
    exact ⟨rfl, rfl⟩

/-- 两个圆心在圆上的距离等于 `|s - round s|`，`s := t - t'`。 -/
lemma dist_coe_coe_eq_abs_round_b (t t' : ℝ) :
    dist (((t : ℝ) : AddCircle (1:ℝ))) (((t' : ℝ) : AddCircle (1:ℝ)))
      = |(t - t') - (round (t - t') : ℝ)| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  have hz : (((round (t - t') : ℝ)) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨round (t - t'), by simp [zsmul_eq_mul]⟩
  have hshift : (((t - t' - (round (t - t') : ℝ)) : ℝ) : AddCircle (1:ℝ))
      = (((t - t') : ℝ) : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_sub, hz, sub_zero]
  rw [← hshift]
  exact (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).2 (by simpa using abs_sub_round (t - t'))

/-- 下界：圆心距离 ≥ `D/(qq')`，`D = 2` 当且仅当 `q, q'` 都偶，否则 `D = 1`。 -/
lemma abs_round_le_b {q b q' b' : ℕ} (hq1 : 1 ≤ q) (hq1' : 1 ≤ q') (hlt : b < q) (hlt' : b' < q')
    (hbc : Nat.Coprime b q) (hbc' : Nat.Coprime b' q') (hne : (q, b) ≠ (q', b')) :
    (if Even q ∧ Even q' then (2 : ℝ) else 1) / (q * q')
      ≤ |((b : ℝ) / (q : ℝ) - (b' : ℝ) / (q' : ℝ))
          - (round ((b : ℝ) / (q : ℝ) - (b' : ℝ) / (q' : ℝ)) : ℝ)| := by
  set t : ℝ := (b : ℝ) / (q : ℝ) with ht
  set t' : ℝ := (b' : ℝ) / (q' : ℝ) with ht'
  set s : ℝ := t - t' with hs
  set z : ℤ := round s with hzdef
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  set N : ℤ := (b : ℤ) * (q' : ℤ) - (b' : ℤ) * (q : ℤ) - z * (q : ℤ) * (q' : ℤ) with hN
  have hNs : s - (z : ℝ) = (N : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
    rw [hs, ht, ht', hN]; push_cast; field_simp
  have hNne : N ≠ 0 := by
    intro hN0
    have hsz : s - (z : ℝ) = 0 := by rw [hNs, hN0]; simp
    have hst : s = (z : ℝ) := by linarith
    have ht1 : t < 1 := by
      rw [ht, div_lt_one hqr]; exact_mod_cast hlt
    have ht1' : t' < 1 := by
      rw [ht', div_lt_one hqr']; exact_mod_cast hlt'
    have htz : z = 0 := by
      have ht0 : (0 : ℝ) ≤ t := by rw [ht]; positivity
      have ht0' : (0 : ℝ) ≤ t' := by rw [ht']; positivity
      have hs1 : -1 < s ∧ s < 1 := by
        constructor <;> linarith [hs, ht, ht', ht0, ht0', ht1, ht1']
      have habs : |(z : ℝ)| < 1 := by rw [← hst]; exact abs_lt.2 hs1
      have h1' : z < 1 := by exact_mod_cast (abs_lt.1 habs).2
      have h2' : (-1 : ℤ) < z := by exact_mod_cast (abs_lt.1 habs).1
      omega
    have htt' : t = t' := by
      have h0 : s = 0 := by rw [hst]; simp [htz]
      rw [hs] at h0
      linarith
    obtain ⟨hqq, hbb⟩ := center_inj_b hlt hlt' hbc hbc' htt'
    exact hne (by simp [hqq, hbb])
  have hD : (if Even q ∧ Even q' then (2 : ℤ) else 1) ≤ |N| := by
    by_cases hev : Even q ∧ Even q'
    · obtain ⟨m, hm⟩ := hev.1
      obtain ⟨m', hm'⟩ := hev.2
      have hqE : (q : ℤ) = 2 * (m : ℤ) := by omega
      have hqE' : (q' : ℤ) = 2 * (m' : ℤ) := by omega
      have h2 : (2 : ℤ) ∣ N := by
        have h2a : (2 : ℤ) ∣ (b : ℤ) * (q' : ℤ) := ⟨(b : ℤ) * (m' : ℤ), by rw [hqE']; ring⟩
        have h2b : (2 : ℤ) ∣ (b' : ℤ) * (q : ℤ) := ⟨(b' : ℤ) * (m : ℤ), by rw [hqE]; ring⟩
        have h2c : (2 : ℤ) ∣ z * (q : ℤ) * (q' : ℤ) :=
          ⟨z * (q : ℤ) * (m' : ℤ), by rw [hqE']; ring⟩
        exact Int.dvd_sub (Int.dvd_sub h2a h2b) h2c
      simp only [hev, ite_true]
      obtain ⟨k, hk⟩ := h2
      have hkne : k ≠ 0 := by rintro rfl; rw [hk] at hNne; simp at hNne
      have hpos : (0 : ℤ) < |k| := abs_pos.2 hkne
      rw [hk, abs_mul]
      norm_num
      omega
    · simp only [hev, ite_false]
      have hpos : (0 : ℤ) < |N| := abs_pos.2 hNne
      omega
  have hcast : (if Even q ∧ Even q' then (2 : ℝ) else 1)
      = ((if Even q ∧ Even q' then (2 : ℤ) else 1) : ℝ) := by
    by_cases hev : Even q ∧ Even q' <;> simp [hev]
  calc (if Even q ∧ Even q' then (2 : ℝ) else 1) / (q * q')
      = ((if Even q ∧ Even q' then (2 : ℤ) else 1) : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
        rw [hcast]
    _ ≤ |(N : ℝ)| / ((q : ℝ) * (q' : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hD
    _ = |(N : ℝ) / ((q : ℝ) * (q' : ℝ))| := by
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (q:ℝ) * (q':ℝ))]
    _ = |s - (z : ℝ)| := by rw [← hNs]
    _ = |((b : ℝ) / (q : ℝ) - (b' : ℝ) / (q' : ℝ))
          - (round ((b : ℝ) / (q : ℝ) - (b' : ℝ) / (q' : ℝ)) : ℝ)| := by
        simp only [hs, ht, ht', hzdef]

/-- 两个不同的弧不相交。 -/
lemma arc_disjoint_b {δ₀ Q x : ℝ} (hx : 0 < x) (hδ : 0 < δ₀) (hQ : 0 < Q)
    (hQx : δ₀ * Q ^ 2 ≤ x / 2) {q b q' b' : ℕ} (hq : q ∈ Qset Q) (hb : b ∈ Bset q)
    (hq' : q' ∈ Qset Q) (hb' : b' ∈ Bset q') (hne : (q, b) ≠ (q', b')) :
    Disjoint (arc δ₀ Q x q b) (arc δ₀ Q x q' b') := by
  obtain ⟨hqI, hqt⟩ := Finset.mem_filter.1 hq
  obtain ⟨hqI', hqt'⟩ := Finset.mem_filter.1 hq'
  obtain ⟨hbr, hbc⟩ := Finset.mem_filter.1 hb
  obtain ⟨hbr', hbc'⟩ := Finset.mem_filter.1 hb'
  obtain ⟨hq1, -⟩ := Finset.mem_Icc.1 hqI
  obtain ⟨hq1', -⟩ := Finset.mem_Icc.1 hqI'
  have hlt : b < q := Finset.mem_range.1 hbr
  have hlt' : b' < q' := Finset.mem_range.1 hbr'
  set c : AddCircle (1:ℝ) := (((b : ℝ) / (q : ℝ)) : AddCircle (1:ℝ)) with hc
  set c' : AddCircle (1:ℝ) := (((b' : ℝ) / (q' : ℝ)) : AddCircle (1:ℝ)) with hc'
  rw [Set.disjoint_left]
  intro α h1 h2
  rw [arc, Set.mem_setOf_eq] at h1 h2
  have h1' : dist c α < wrad δ₀ Q x q := by rw [hc, dist_comm]; exact h1
  have h2' : dist α c' < wrad δ₀ Q x q' := by rw [hc']; exact h2
  have hlow := abs_round_le_b hq1 hq1' hlt hlt' hbc hbc' hne
  have hdist := dist_coe_coe_eq_abs_round_b ((b : ℝ) / (q : ℝ)) ((b' : ℝ) / (q' : ℝ))
  rw [← hc, ← hc'] at hdist
  have hlow' : wrad δ₀ Q x q + wrad δ₀ Q x q' ≤ dist c c' := by
    rw [hdist]
    exact (wrad_add_le_b hx hδ hQ hQx hq1 hq1' hqt hqt').trans hlow
  have htri : dist c c' < wrad δ₀ Q x q + wrad δ₀ Q x q' := by
    have := dist_triangle c α c'
    linarith
  linarith

/-- 抽象版：两两不交的集合族，指示函数和 ≤ 1。 -/
lemma sum_indicator_le_one_gen {ι : Type*} {s : Finset ι} {t : ι → Finset ℕ}
    {A : ι → ℕ → Set (AddCircle (1:ℝ))}
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, ∀ b ∈ t i, ∀ b' ∈ t j, (i, b) ≠ (j, b') →
      Disjoint (A i b) (A j b')) (α : AddCircle (1:ℝ)) :
    (∑ i ∈ s, ∑ b ∈ t i, (A i b).indicator (fun _ => (1:ℝ)) α) ≤ 1 := by
  classical
  by_cases h : ∃ i ∈ s, ∃ b ∈ t i, α ∈ A i b
  · obtain ⟨i₀, hi₀, b₀, hb₀, hin⟩ := h
    have hzero : ∀ i ∈ s, ∀ b ∈ t i, (i, b) ≠ (i₀, b₀) →
        (A i b).indicator (fun _ => (1:ℝ)) α = 0 := by
      intro i hi b hb hne
      have hd := hdisj i hi i₀ hi₀ b hb b₀ hb₀ hne
      have hnot : α ∉ A i b := by
        intro hmem
        have hinter : α ∈ A i b ∩ A i₀ b₀ := ⟨hmem, hin⟩
        have hemp : A i b ∩ A i₀ b₀ = ∅ := Set.disjoint_iff_inter_eq_empty.1 hd
        rw [hemp] at hinter
        simp at hinter
      exact Set.indicator_of_notMem hnot 1
    have h1 : (∑ b ∈ t i₀, (A i₀ b).indicator (fun _ => (1:ℝ)) α) = 1 := by
      refine (Finset.sum_eq_single (s := t i₀) b₀
        (fun b hb hne => hzero i₀ hi₀ b hb (fun hh => hne (congrArg Prod.snd hh)))
        (fun hnot => absurd hb₀ hnot)).trans ?_
      rw [Set.indicator_of_mem hin]
    have h2 : (∑ i ∈ s, ∑ b ∈ t i, (A i b).indicator (fun _ => (1:ℝ)) α) = 1 := by
      refine (Finset.sum_eq_single (s := s) i₀
        (fun i hi hne => Finset.sum_eq_zero
          (fun b hb => hzero i hi b hb (fun hh => hne (congrArg Prod.fst hh))))
        (fun hnot => absurd hi₀ hnot)).trans ?_
      exact h1
    rw [h2]
  · push_neg at h
    have hz : (∑ i ∈ s, ∑ b ∈ t i, (A i b).indicator (fun _ => (1:ℝ)) α) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro b hb
      exact Set.indicator_of_notMem (fun hmem => h i hi b hb hmem) 1
    rw [hz]
    exact zero_le_one

/-- 弧族版。 -/
lemma sum_indicator_le_one_b {δ₀ Q x : ℝ} (hx : 0 < x) (hδ : 0 < δ₀) (hQ : 0 < Q)
    (hQx : δ₀ * Q ^ 2 ≤ x / 2) (α : AddCircle (1:ℝ)) :
    (∑ q ∈ Qset Q, ∑ b ∈ Bset q, (arc δ₀ Q x q b).indicator (fun _ => (1:ℝ)) α) ≤ 1 :=
  sum_indicator_le_one_gen (s := Qset Q) (t := fun q => Bset q)
    (A := fun q b => arc δ₀ Q x q b)
    (fun q hq q' hq' b hb b' hb' hne => arc_disjoint_b hx hδ hQ hQx hq hb hq' hb' hne) α

/-- 弧上的被积函数（把 `arc` 的展开收敛到一处）。 -/
noncomputable def Fb (δ₀ Q x : ℝ) (g : AddCircle (1:ℝ) → ℝ) :
    ℕ → ℕ → AddCircle (1:ℝ) → ℝ :=
  fun q b α => g α * (arc δ₀ Q x q b).indicator (fun _ => (1:ℝ)) α

end Helfgott

open Helfgott

/-- 弧两两不交 ⇒ 各弧积分之和 ≤ 整圆积分。 -/
theorem solution (g : AddCircle (1:ℝ) → ℝ) (hg : Continuous g) (hg0 : ∀ α, 0 ≤ g α)
    {δ₀ Q x : ℝ} (hx : 0 < x) (hδ₀ : 0 < δ₀) (hQ : 0 < Q) (hQx : δ₀ * Q ^ 2 ≤ x / 2) :
    (∑ q ∈ Qset Q, ∑ b ∈ Bset q, ∫ α in arc δ₀ Q x q b, g α) ≤ ∫ α, g α := by
  classical
  have hbdd : BddAbove (Set.range fun α => ‖g α‖) := by
    have := isCompact_univ.bddAbove_image hg.norm.continuousOn
    simpa [Set.image_univ] using this
  obtain ⟨C, hC⟩ := hbdd
  have hgC : ∀ α, ‖g α‖ ≤ C := fun α => hC (Set.mem_range_self α)
  have hgint : Integrable g :=
    Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hgC)
  have hFint : ∀ q ∈ Qset Q, ∀ b ∈ Bset q, Integrable (Fb δ₀ Q x g q b) := by
    intro q hq b hb
    have hms : MeasurableSet (arc δ₀ Q x q b) := Metric.isOpen_ball.measurableSet
    have hind : AEStronglyMeasurable ((arc δ₀ Q x q b).indicator (fun _ => (1:ℝ))) :=
      ((measurable_const (a := (1:ℝ))).indicator hms).aestronglyMeasurable
    have hb1 : ∀ α, ‖(arc δ₀ Q x q b).indicator (fun _ => (1:ℝ)) α‖ ≤ 1 := by
      intro α
      by_cases hmem : α ∈ arc δ₀ Q x q b
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    have hm := hgint.mul_bdd (c := 1) hind (Filter.Eventually.of_forall hb1)
    refine Integrable.congr hm (Filter.Eventually.of_forall fun α => ?_)
    simp [Fb]
  have harc : ∀ q ∈ Qset Q, ∀ b ∈ Bset q,
      ∫ α in arc δ₀ Q x q b, g α = ∫ α, Fb δ₀ Q x g q b α := by
    intro q hq b hb
    have hms : MeasurableSet (arc δ₀ Q x q b) := Metric.isOpen_ball.measurableSet
    rw [← integral_indicator hms]
    refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    by_cases hmem : α ∈ arc δ₀ Q x q b
    · simp [Fb, Set.indicator_of_mem hmem]
    · simp [Fb, Set.indicator_of_notMem hmem]
  have hFint2 : ∀ q ∈ Qset Q, Integrable (fun α => ∑ b ∈ Bset q, Fb δ₀ Q x g q b α) :=
    fun q hq => integrable_finsetSum _ (fun b hb => hFint q hq b hb)
  have hFsint : Integrable (fun α => ∑ q ∈ Qset Q, ∑ b ∈ Bset q, Fb δ₀ Q x g q b α) :=
    integrable_finsetSum _ hFint2
  have hstep : (∫ α, (∑ q ∈ Qset Q, ∑ b ∈ Bset q, Fb δ₀ Q x g q b α))
      = ∑ q ∈ Qset Q, ∑ b ∈ Bset q, ∫ α, Fb δ₀ Q x g q b α := by
    rw [integral_finsetSum (Qset Q) hFint2]
    exact Finset.sum_congr rfl (fun q hq =>
      integral_finsetSum (Bset q) (fun b hb => hFint q hq b hb))
  have hmain : (∫ α, (∑ q ∈ Qset Q, ∑ b ∈ Bset q, Fb δ₀ Q x g q b α)) ≤ ∫ α, g α := by
    refine integral_mono hFsint hgint (fun α => ?_)
    have hS := sum_indicator_le_one_b hx hδ₀ hQ hQx α
    have hpull : (∑ q ∈ Qset Q, ∑ b ∈ Bset q, Fb δ₀ Q x g q b α)
        = g α * (∑ q ∈ Qset Q, ∑ b ∈ Bset q,
            (arc δ₀ Q x q b).indicator (fun _ => (1:ℝ)) α) := by
      simp only [Fb, Finset.mul_sum]
    rw [hpull]
    exact mul_le_of_le_one_right (hg0 α) hS
  calc (∑ q ∈ Qset Q, ∑ b ∈ Bset q, ∫ α in arc δ₀ Q x q b, g α)
      = ∑ q ∈ Qset Q, ∑ b ∈ Bset q, ∫ α, Fb δ₀ Q x g q b α :=
        Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun b hb => harc q hq b hb))
    _ = ∫ α, (∑ q ∈ Qset Q, ∑ b ∈ Bset q, Fb δ₀ Q x g q b α) := hstep.symm
    _ ≤ ∫ α, g α := hmain
