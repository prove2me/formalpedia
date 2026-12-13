-- Prove2me | solution 1 for CatalyticLorenzRE.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T18:49:50.083774+00:00
-- url     : https://prove2.me/submissions/c3caa3d6-6298-489e-98bb-f0a7d9eac71f

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

set_option autoImplicit false

open Filter Topology

namespace CatalyticLorenzRE
namespace L24

def hc {n : ℕ} (p q : Fin n → ℝ) (γ : ℝ) : ℝ := ∑ i, max (p i - γ * q i) 0

structure Ok {n : ℕ} (p q : Fin n → ℝ) : Prop where
  hp : ∀ i, 0 ≤ p i
  hq : ∀ i, 0 ≤ q i
  sp : ∑ i, p i = 1
  sq : ∑ i, q i = 1
  supp : ∀ i, q i = 0 → p i = 0

def feas {n : ℕ} (p q : Fin n → ℝ) (r : ℝ) : Set ℝ :=
  {v : ℝ | ∃ Λ : Fin n → ℝ, (∀ x, Λ x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∑ x, Λ x * q x = r ∧ v = ∑ x, Λ x * p x}

noncomputable def LL {n : ℕ} (p q : Fin n → ℝ) (r : ℝ) : ℝ := sSup (feas p q r)

variable {n : ℕ} {p q : Fin n → ℝ}

lemma feas_le_one (h : Ok p q) {r v : ℝ} (hv : v ∈ feas p q r) : v ≤ 1 := by
  obtain ⟨Λ, hΛ, _, rfl⟩ := hv
  calc ∑ x, Λ x * p x ≤ ∑ x, p x :=
        Finset.sum_le_sum (fun i _ => by
          nlinarith [mul_nonneg (h.hp i) (sub_nonneg.2 (hΛ i).2)])
    _ = 1 := h.sp

lemma feas_nonneg (h : Ok p q) {r v : ℝ} (hv : v ∈ feas p q r) : 0 ≤ v := by
  obtain ⟨Λ, hΛ, _, rfl⟩ := hv
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hΛ i).1 (h.hp i))

lemma feas_bdd (h : Ok p q) (r : ℝ) : BddAbove (feas p q r) :=
  ⟨1, fun _ hv => feas_le_one h hv⟩

lemma feas_ne (h : Ok p q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : (feas p q r).Nonempty :=
  ⟨∑ x, r * p x, fun _ => r, fun _ => hr, by rw [← Finset.mul_sum, h.sq, mul_one], rfl⟩

lemma LL_nonneg (h : Ok p q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ LL p q r := by
  obtain ⟨v, hv⟩ := feas_ne h hr
  exact (feas_nonneg h hv).trans (le_csSup (feas_bdd h r) hv)

lemma LL_le_one (h : Ok p q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : LL p q r ≤ 1 :=
  csSup_le (feas_ne h hr) (fun _ hv => feas_le_one h hv)

lemma hc_nonneg (γ : ℝ) : 0 ≤ hc p q γ :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

lemma hc_le_one (h : Ok p q) {γ : ℝ} (hγ : 0 ≤ γ) : hc p q γ ≤ 1 := by
  unfold hc
  calc ∑ i, max (p i - γ * q i) 0 ≤ ∑ i, p i := Finset.sum_le_sum (fun i _ => by
          apply max_le
          · nlinarith [mul_nonneg hγ (h.hq i)]
          · exact h.hp i)
    _ = 1 := h.sp

lemma term_le {Λ d : ℝ} (hΛ : Λ ∈ Set.Icc (0 : ℝ) 1) : Λ * d ≤ max d 0 := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd]; nlinarith [mul_nonneg hd (sub_nonneg.2 hΛ.2)]
  · rw [max_eq_right hd]; nlinarith [mul_nonneg hΛ.1 (neg_nonneg.2 hd)]

lemma sum_split (Λ p q : Fin n → ℝ) (γ : ℝ) :
    ∑ i, Λ i * p i = ∑ i, Λ i * (p i - γ * q i) + γ * ∑ i, Λ i * q i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma weak (h : Ok p q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (γ : ℝ) :
    LL p q r ≤ hc p q γ + γ * r := by
  refine csSup_le (feas_ne h hr) ?_
  rintro v ⟨Λ, hΛ, hs, rfl⟩
  have h1 : ∑ i, Λ i * (p i - γ * q i) ≤ hc p q γ :=
    Finset.sum_le_sum (fun i _ => term_le (hΛ i))
  have h2 := sum_split Λ p q γ
  rw [hs] at h2
  linarith

lemma exists_r (h : Ok p q) (γ : ℝ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, hc p q γ ≤ LL p q r - γ * r := by
  set Λ : Fin n → ℝ := fun i => if γ * q i < p i then 1 else 0 with hΛdef
  have hΛ : ∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    simp only [hΛdef]; split_ifs <;> simp
  set r := ∑ i, Λ i * q i with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg (fun i _ => mul_nonneg (hΛ i).1 (h.hq i))
  have hr1 : r ≤ 1 := by
    rw [← h.sq]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [mul_nonneg (h.hq i) (sub_nonneg.2 (hΛ i).2)])
  have hcEq : hc p q γ = ∑ i, Λ i * (p i - γ * q i) := by
    unfold hc
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hΛdef]
    split_ifs with h1
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  have h2 := sum_split Λ p q γ
  have hle : ∑ i, Λ i * p i ≤ LL p q r :=
    le_csSup (feas_bdd h r) ⟨Λ, hΛ, rfl, rfl⟩
  exact ⟨r, ⟨hr0, hr1⟩, by linarith⟩

lemma large_zero (h : Ok p q) : ∃ γ0 : ℝ, 0 ≤ γ0 ∧ ∀ γ, γ0 ≤ γ → hc p q γ = 0 := by
  refine ⟨∑ i, p i / q i, Finset.sum_nonneg (fun i _ => div_nonneg (h.hp i) (h.hq i)),
    fun γ hγ => ?_⟩
  unfold hc
  apply Finset.sum_eq_zero
  intro i _
  apply max_eq_right
  by_cases hqi : q i = 0
  · simp [hqi, h.supp i hqi]
  · have hqpos : 0 < q i := lt_of_le_of_ne (h.hq i) (Ne.symm hqi)
    have h1 : p i / q i ≤ ∑ j, p j / q j :=
      Finset.single_le_sum (f := fun j => p j / q j)
        (fun j _ => div_nonneg (h.hp j) (h.hq j)) (Finset.mem_univ i)
    have h2 : p i / q i ≤ γ := h1.trans hγ
    rw [div_le_iff₀ hqpos] at h2
    linarith

lemma exists_min (h : Ok p q) {r : ℝ} (hr : 0 ≤ r) :
    ∃ γs : ℝ, 0 ≤ γs ∧ ∀ γ, 0 ≤ γ → hc p q γs + γs * r ≤ hc p q γ + γ * r := by
  obtain ⟨γ0, h0, hz⟩ := large_zero h
  have hcont : Continuous (fun γ => hc p q γ + γ * r) := by unfold hc; fun_prop
  obtain ⟨γs, hmem, hmin⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := γ0)).exists_isMinOn ⟨0, le_refl _, h0⟩
      hcont.continuousOn
  refine ⟨γs, hmem.1, fun γ hγ => ?_⟩
  by_cases hle : γ ≤ γ0
  · exact isMinOn_iff.1 hmin γ ⟨hγ, hle⟩
  · push Not at hle
    have h1 : hc p q γs + γs * r ≤ hc p q γ0 + γ0 * r := isMinOn_iff.1 hmin γ0 ⟨h0, le_refl _⟩
    rw [hz γ hle.le]
    rw [hz γ0 le_rfl] at h1
    nlinarith

noncomputable def Aset (p q : Fin n → ℝ) (γ : ℝ) : ℝ := ∑ i, if γ * q i < p i then q i else 0
noncomputable def Cset (p q : Fin n → ℝ) (γ : ℝ) : ℝ := ∑ i, if γ * q i = p i then q i else 0
noncomputable def Bset (p q : Fin n → ℝ) (γ : ℝ) : ℝ := ∑ i, if γ * q i ≤ p i then q i else 0

lemma B_eq (p q : Fin n → ℝ) (γ : ℝ) : Bset p q γ = Aset p q γ + Cset p q γ := by
  unfold Bset Aset Cset
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_trichotomy (γ * q i) (p i) with h | h | h
  · simp [h, h.ne, h.le]
  · simp [h]
  · simp [not_lt.2 h.le, h.ne', not_le.2 h]

lemma right_cond (h : Ok p q) (γ r : ℝ) (hγ : 0 ≤ γ)
    (hmin : ∀ g, 0 ≤ g → hc p q γ + γ * r ≤ hc p q g + g * r) : Aset p q γ ≤ r := by
  have key : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), max (p i - (γ + ε) * q i) 0 =
      max (p i - γ * q i) 0 - ε * (if γ * q i < p i then q i else 0) := by
    intro i
    by_cases hc' : γ * q i < p i
    · have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * q i < p i - γ * q i := by
        have hcont : Continuous (fun ε : ℝ => ε * q i) := by fun_prop
        exact (hcont.continuousAt (x := 0)).eventually (gt_mem_nhds (by simpa using (by linarith : (0:ℝ) < p i - γ * q i)))
      filter_upwards [nhdsWithin_le_nhds hev] with ε hε
      have e1 : max (p i - (γ + ε) * q i) 0 = p i - (γ + ε) * q i := max_eq_left (by nlinarith)
      have e2 : max (p i - γ * q i) 0 = p i - γ * q i := max_eq_left (by linarith)
      rw [if_pos hc', e1, e2]; ring
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      have e1 : max (p i - (γ + ε) * q i) 0 = 0 :=
        max_eq_right (by nlinarith [mul_nonneg hε'.le (h.hq i)])
      have e2 : max (p i - γ * q i) 0 = 0 := max_eq_right (by linarith)
      rw [if_neg hc', e1, e2]; ring
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), hc p q (γ + ε) = hc p q γ - ε * Aset p q γ := by
    filter_upwards [Filter.eventually_all.2 key] with ε hε
    unfold hc Aset
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hε i)
  obtain ⟨ε, hε, hεpos⟩ := (ev.and self_mem_nhdsWithin).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  have := hmin (γ + ε) (by linarith)
  rw [hε] at this
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos hεpos' (sub_pos.2 hlt)]

lemma left_cond (h : Ok p q) (γ r : ℝ) (hγ : 0 < γ)
    (hmin : ∀ g, 0 ≤ g → hc p q γ + γ * r ≤ hc p q g + g * r) : r ≤ Bset p q γ := by
  have key : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), max (p i - (γ - ε) * q i) 0 =
      max (p i - γ * q i) 0 + ε * (if γ * q i ≤ p i then q i else 0) := by
    intro i
    by_cases hc' : γ * q i ≤ p i
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      have e1 : max (p i - (γ - ε) * q i) 0 = p i - (γ - ε) * q i :=
        max_eq_left (by nlinarith [mul_nonneg hε'.le (h.hq i)])
      have e2 : max (p i - γ * q i) 0 = p i - γ * q i := max_eq_left (by linarith)
      rw [if_pos hc', e1, e2]; ring
    · push Not at hc'
      have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * q i < γ * q i - p i := by
        have hcont : Continuous (fun ε : ℝ => ε * q i) := by fun_prop
        exact (hcont.continuousAt (x := 0)).eventually (gt_mem_nhds (by simpa using (by linarith : (0:ℝ) < γ * q i - p i)))
      filter_upwards [nhdsWithin_le_nhds hev] with ε hε
      have e1 : max (p i - (γ - ε) * q i) 0 = 0 := max_eq_right (by nlinarith)
      have e2 : max (p i - γ * q i) 0 = 0 := max_eq_right (by linarith)
      rw [if_neg (not_le.2 hc'), e1, e2]; ring
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), hc p q (γ - ε) = hc p q γ + ε * Bset p q γ := by
    filter_upwards [Filter.eventually_all.2 key] with ε hε
    unfold hc Bset
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hε i)
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < γ := nhdsWithin_le_nhds (gt_mem_nhds hγ)
  obtain ⟨ε, ⟨hε, hεl⟩, hεpos⟩ := ((ev.and hlt).and self_mem_nhdsWithin).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  have := hmin (γ - ε) (by linarith)
  rw [hε] at this
  by_contra hlt'
  push Not at hlt'
  nlinarith [mul_pos hεpos' (sub_pos.2 hlt')]

lemma strong_duality (h : Ok p q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ γ : ℝ, 0 ≤ γ ∧ hc p q γ + γ * r ≤ LL p q r := by
  obtain ⟨γ, hγ, hmin⟩ := exists_min h hr.1
  have hA := right_cond h γ r hγ hmin
  have hB : r ≤ Aset p q γ + Cset p q γ := by
    rw [← B_eq]
    rcases hγ.eq_or_lt with h0 | h0
    · unfold Bset
      have : ∀ i, (if γ * q i ≤ p i then q i else 0) = q i := fun i => by
        rw [← h0]; simp [h.hp i]
      rw [Finset.sum_congr rfl (fun i _ => this i), h.sq]
      exact hr.2
    · exact left_cond h γ r h0 hmin
  have hC : 0 ≤ Cset p q γ :=
    Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [h.hq i])
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Aset p q γ + t * Cset p q γ = r := by
    by_cases hc0 : Cset p q γ = 0
    · exact ⟨0, le_rfl, zero_le_one, by rw [hc0]; linarith⟩
    · have hcp : 0 < Cset p q γ := lt_of_le_of_ne hC (Ne.symm hc0)
      refine ⟨(r - Aset p q γ) / Cset p q γ, div_nonneg (by linarith) hC,
        (div_le_one hcp).2 (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ hc0]; ring
  set Λ : Fin n → ℝ := fun i =>
    (if γ * q i < p i then 1 else 0) + t * (if γ * q i = p i then 1 else 0) with hΛdef
  have hΛ : ∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    simp only [hΛdef]
    rcases lt_trichotomy (γ * q i) (p i) with h1 | h1 | h1
    · simp [h1, h1.ne]
    · simp [h1, ht0, ht1]
    · simp [not_lt.2 h1.le, h1.ne']
  have hq : ∑ i, Λ i * q i = r := by
    rw [← ht]
    unfold Aset Cset
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hΛdef]
    rcases lt_trichotomy (γ * q i) (p i) with h1 | h1 | h1
    · simp [h1, h1.ne]
    · simp [h1]
    · simp [not_lt.2 h1.le, h1.ne']
  have hcEq : hc p q γ = ∑ i, Λ i * (p i - γ * q i) := by
    unfold hc
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hΛdef]
    rcases lt_trichotomy (γ * q i) (p i) with h1 | h1 | h1
    · rw [max_eq_left (by linarith)]; simp [h1, h1.ne]
    · have : p i - γ * q i = 0 := by linarith
      rw [this]; simp
    · rw [max_eq_right (by linarith)]; simp [not_lt.2 h1.le, h1.ne']
  have h2 := sum_split Λ p q γ
  rw [hq] at h2
  have hle : ∑ i, Λ i * p i ≤ LL p q r :=
    le_csSup (feas_bdd h r) ⟨Λ, hΛ, hq, rfl⟩
  exact ⟨γ, hγ, by linarith⟩

lemma bdd_h (hX : Ok p q) {n' : ℕ} {p' q' : Fin n' → ℝ} (hY : Ok p' q') :
    BddAbove (Set.range fun γ : Set.Ici (0 : ℝ) => |hc p q γ - hc p' q' γ|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  have h1 := hc_le_one hX hγ
  have h2 := hc_le_one hY hγ
  have h3 := hc_nonneg (p := p) (q := q) γ
  have h4 := hc_nonneg (p := p') (q := q') γ
  show |_| ≤ 1
  rw [abs_le]; constructor <;> linarith

lemma bdd_L (hX : Ok p q) {n' : ℕ} {p' q' : Fin n' → ℝ} (hY : Ok p' q') :
    BddAbove (Set.range fun r : Set.Icc (0 : ℝ) 1 => |LL p q r - LL p' q' r|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨r, hr⟩, rfl⟩
  have h1 := LL_le_one hX hr
  have h2 := LL_le_one hY hr
  have h3 := LL_nonneg hX hr
  have h4 := LL_nonneg hY hr
  show |_| ≤ 1
  rw [abs_le]; constructor <;> linarith

lemma main_gen {n' : ℕ} {p' q' : Fin n' → ℝ} (hX : Ok p q) (hY : Ok p' q') :
    (⨆ γ : Set.Ici (0 : ℝ), |hc p q γ - hc p' q' γ|) =
      ⨆ r : Set.Icc (0 : ℝ) 1, |LL p q r - LL p' q' r| := by
  haveI : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.2 le_rfl⟩⟩
  haveI : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  apply le_antisymm
  · refine ciSup_le (fun ⟨γ, hγ⟩ => ?_)
    obtain ⟨r1, hr1, e1⟩ := exists_r hX γ
    obtain ⟨r2, hr2, e2⟩ := exists_r hY γ
    have w1 := weak hY hr1 γ
    have w2 := weak hX hr2 γ
    have s1 : |LL p q r1 - LL p' q' r1| ≤ ⨆ r : Set.Icc (0 : ℝ) 1, |LL p q r - LL p' q' r| :=
      le_ciSup (bdd_L hX hY) ⟨r1, hr1⟩
    have s2 : |LL p q r2 - LL p' q' r2| ≤ ⨆ r : Set.Icc (0 : ℝ) 1, |LL p q r - LL p' q' r| :=
      le_ciSup (bdd_L hX hY) ⟨r2, hr2⟩
    have a1 := le_abs_self (LL p q r1 - LL p' q' r1)
    have a2 := neg_le_abs (LL p q r2 - LL p' q' r2)
    show |hc p q γ - hc p' q' γ| ≤ _
    rw [abs_le]; constructor <;> linarith
  · refine ciSup_le (fun ⟨r, hr⟩ => ?_)
    obtain ⟨g1, hg1, d1⟩ := strong_duality hY hr
    obtain ⟨g2, hg2, d2⟩ := strong_duality hX hr
    have w1 := weak hX hr g1
    have w2 := weak hY hr g2
    have s1 : |hc p q g1 - hc p' q' g1| ≤ ⨆ γ : Set.Ici (0 : ℝ), |hc p q γ - hc p' q' γ| :=
      le_ciSup (bdd_h hX hY) ⟨g1, hg1⟩
    have s2 : |hc p q g2 - hc p' q' g2| ≤ ⨆ γ : Set.Ici (0 : ℝ), |hc p q γ - hc p' q' γ| :=
      le_ciSup (bdd_h hX hY) ⟨g2, hg2⟩
    have a1 := le_abs_self (hc p q g1 - hc p' q' g1)
    have a2 := neg_le_abs (hc p q g2 - hc p' q' g2)
    show |LL p q r - LL p' q' r| ≤ _
    rw [abs_le]; constructor <;> linarith

lemma ok_of_isFin (X : CPair) (hX : X.IsFin) : Ok X.p X.q :=
  ⟨hX.1.1, hX.2.1.1, hX.1.2, hX.2.1.2, hX.2.2⟩

end L24

theorem main (X Y : CPair) (hX : X.IsFin) (hY : Y.IsFin) :
    supNorm (fun γ => X.curve γ - Y.curve γ) =
      ⨆ r : Set.Icc (0 : ℝ) 1, |lorenzCl X r - lorenzCl Y r| :=
  L24.main_gen (L24.ok_of_isFin X hX) (L24.ok_of_isFin Y hY)

end CatalyticLorenzRE

theorem solution (X Y : CatalyticLorenzRE.CPair) (hX : X.IsFin) (hY : Y.IsFin) :
    CatalyticLorenzRE.supNorm (fun γ => X.curve γ - Y.curve γ) =
      ⨆ r : Set.Icc (0 : ℝ) 1, |CatalyticLorenzRE.lorenzCl X r - CatalyticLorenzRE.lorenzCl Y r| :=
  CatalyticLorenzRE.main X Y hX hY
