-- Prove2me | solution 1 for DecodablePOMDP.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:51:26.91973+00:00
-- url     : https://prove2.me/submissions/22fcbe8f-1cb1-43a7-85f7-7d9d097fcfe7

import Mathlib
import Definitions.hex_dd.hex_6b.Def_CalibratedCE_Forecast_IsDist
import Definitions.hex_42.hex_bd.Def_DecodablePOMDP_Grid

open CalibratedCE.Forecast DecodablePOMDP

namespace DP6

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma gridN_ge [Nonempty ι] (η : ℝ) (hη : 0 < η) :
    2 * (Fintype.card ι : ℝ) ≤ η * (gridN ι η : ℝ) := by
  have h := Nat.le_ceil (2 * (Fintype.card ι : ℝ) / η)
  rw [div_le_iff₀ hη] at h
  unfold gridN
  linarith

lemma gridN_pos [Nonempty ι] (η : ℝ) (hη : 0 < η) : 0 < (gridN ι η : ℝ) := by
  have h := gridN_ge (ι := ι) η hη
  have hd : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  by_contra hc
  push_neg at hc
  nlinarith

lemma face [Nonempty ι] (η : ℝ) (hη : 0 < η)
    (𝒜 : Finset ι) (qstar : ι) (hq : qstar ∈ 𝒜) (w : ι → ℝ) (hw : IsDist w)
    (hsupp : ∀ i, i ∉ 𝒜 → w i = 0) :
    roundToFace η 𝒜 qstar w ∈ latticeGrid ι η ∧ (∀ i, i ∉ 𝒜 → roundToFace η 𝒜 qstar w i = 0) ∧
      ∑ i, |w i - roundToFace η 𝒜 qstar w i| ≤ η := by
  set n := gridN ι η with hn
  have hnpos : 0 < (n : ℝ) := gridN_pos η hη
  set fl : ι → ℕ := fun p => ⌊(n : ℝ) * w p⌋₊ with hfl
  have hnw : ∀ p, 0 ≤ (n : ℝ) * w p := fun p => mul_nonneg hnpos.le (hw.1 p)
  have hfl_le : ∀ p, (fl p : ℝ) ≤ n * w p := fun p => Nat.floor_le (hnw p)
  have hfl_lt : ∀ p, (n : ℝ) * w p < fl p + 1 := fun p => Nat.lt_floor_add_one _
  set F : ℕ := ∑ p ∈ 𝒜.erase qstar, fl p with hF
  have hsumA : ∑ p ∈ 𝒜.erase qstar, w p + w qstar = 1 := by
    rw [Finset.sum_erase_add _ _ hq, ← hw.2]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hsupp i hi)
  have hFn : F ≤ n := by
    have : (F : ℝ) ≤ n := by
      rw [hF, Nat.cast_sum]
      calc ∑ p ∈ 𝒜.erase qstar, (fl p : ℝ) ≤ ∑ p ∈ 𝒜.erase qstar, (n : ℝ) * w p :=
            Finset.sum_le_sum fun p _ => hfl_le p
        _ = n * ∑ p ∈ 𝒜.erase qstar, w p := by rw [Finset.mul_sum]
        _ ≤ n * 1 := by
            apply mul_le_mul_of_nonneg_left _ hnpos.le
            have := hw.1 qstar
            linarith
        _ = n := mul_one _
    exact_mod_cast this
  set kn : ι → ℕ := fun q => if q ∈ 𝒜 ∧ q ≠ qstar then fl q else if q = qstar then n - F else 0
    with hkn
  have hkn_le : ∀ q, kn q ≤ n := by
    intro q
    simp only [hkn]
    split_ifs with h1 h2
    · exact le_trans (Finset.single_le_sum (f := fl) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨h1.2, h1.1⟩)) hFn
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  have hkn_sum : ∑ q, kn q = n := by
    have hsplit : ∀ q, kn q = (if q ∈ 𝒜 ∧ q ≠ qstar then fl q else 0) +
        (if q = qstar then n - F else 0) := by
      intro q
      simp only [hkn]
      by_cases h1 : q ∈ 𝒜 ∧ q ≠ qstar
      · simp [h1, h1.2]
      · simp [h1]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun q => q ∈ 𝒜 ∧ q ≠ qstar) = 𝒜.erase qstar := by
      ext q
      simp [and_comm]
    rw [hfe]
    omega
  have hval : ∀ q, roundToFace η 𝒜 qstar w q = (kn q : ℝ) / n := by
    intro q
    simp only [roundToFace, hkn, ← hn]
    split_ifs with h1 h2
    · rfl
    · rw [Nat.cast_sub hFn, sub_div, div_self hnpos.ne', hF, Nat.cast_sum, Finset.sum_div]
    · simp
  refine ⟨?_, ?_, ?_⟩
  · unfold latticeGrid
    rw [Finset.mem_image]
    refine ⟨fun q => ⟨kn q, Nat.lt_succ_of_le (hkn_le q)⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hkn_sum⟩
    · funext q
      rw [hval q]
  · intro i hi
    rw [hval i]
    have : kn i = 0 := by
      simp only [hkn]
      have h2 : i ≠ qstar := fun h => hi (h ▸ hq)
      simp [hi, h2]
    rw [this]
    simp
  · set e : ι → ℝ := fun p => w p - (fl p : ℝ) / n with he
    have he0 : ∀ p, 0 ≤ e p := by
      intro p
      simp only [he]
      rw [sub_nonneg, div_le_iff₀ hnpos]
      linarith [hfl_le p]
    have he1 : ∀ p, e p ≤ 1 / n := by
      intro p
      simp only [he]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnpos]
      linarith [hfl_lt p]
    set E : ℝ := ∑ p ∈ 𝒜.erase qstar, e p with hE
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun p _ => he0 p
    have hpt : ∀ i, |w i - roundToFace η 𝒜 qstar w i| =
        (if i ∈ 𝒜 ∧ i ≠ qstar then e i else 0) + (if i = qstar then E else 0) := by
      intro i
      rw [hval i]
      simp only [hkn]
      by_cases h1 : i ∈ 𝒜 ∧ i ≠ qstar
      · simp only [h1, and_self, if_true, h1.2, if_false, add_zero, ne_eq, not_false_eq_true]
        exact abs_of_nonneg (he0 i)
      · by_cases h2 : i = qstar
        · subst h2
          simp only [h1, if_false, if_true, zero_add]
          have : w i - ((n - F : ℕ) : ℝ) / n = -E := by
            rw [Nat.cast_sub hFn, sub_div, div_self hnpos.ne', hE, hF, Nat.cast_sum,
              Finset.sum_div]
            simp only [he, Finset.sum_sub_distrib]
            linarith
          rw [this, abs_neg, abs_of_nonneg hE0]
        · have hiA : i ∉ 𝒜 := fun h => h1 ⟨h, h2⟩
          simp [h2, hiA, hsupp i hiA]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun q => q ∈ 𝒜 ∧ q ≠ qstar) = 𝒜.erase qstar := by
      ext q
      simp [and_comm]
    rw [hfe, ← hE]
    have hEle : E ≤ (Fintype.card ι : ℝ) / n := by
      calc E ≤ ∑ p ∈ 𝒜.erase qstar, (1 / (n : ℝ)) := Finset.sum_le_sum fun p _ => he1 p
        _ = ((𝒜.erase qstar).card : ℝ) * (1 / n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card ι : ℝ) * (1 / n) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_univ _
        _ = _ := by ring
    have hge := gridN_ge (ι := ι) η hη
    have : (Fintype.card ι : ℝ) / n ≤ η / 2 := by
      rw [div_le_iff₀ hnpos]
      linarith
    linarith

lemma card_bound [Nonempty ι] (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ((latticeGrid ι η).card : ℝ) ≤ (4 * Real.exp 1 / η) ^ Fintype.card ι := by
  set n := gridN ι η with hn
  set d := Fintype.card ι with hd
  have hd1 : 1 ≤ d := Fintype.card_pos
  have hc1 : (latticeGrid ι η).card ≤ (d + n - 1).choose n := by
    unfold latticeGrid
    refine Finset.card_image_le.trans ?_
    have hcard := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset ι)) n
    rw [Finset.card_univ] at hcard
    rw [← hd] at hcard
    rw [← hcard]
    refine Finset.card_le_card_of_injOn
      (fun k => Finsupp.equivFunOnFinite.symm (fun i => (k i : ℕ))) ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
      rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      simpa using hk'
    · intro k _ k' _ hkk
      have := Finsupp.equivFunOnFinite.symm.injective hkk
      funext i
      exact Fin.ext (congr_fun this i)
  have hc2 : (d + n - 1).choose n = (d + n - 1).choose (d - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  set N := d + n - 1 with hN
  have hc3 : ((N.choose (d - 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) :=
    Nat.choose_le_pow_div (d - 1) N
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd1
  have hnlt : (n : ℝ) < 2 * (d : ℝ) / η + 1 := by
    rw [hn]
    unfold gridN
    exact Nat.ceil_lt_add_one (by positivity)
  have hNle : (N : ℝ) / d ≤ 4 / η := by
    have hNc : (N : ℝ) = d + n - 1 := by
      rw [hN, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [div_le_div_iff₀ hdpos hη, hNc]
    have h1 : 2 * (d : ℝ) / η * η = 2 * d := by field_simp
    nlinarith
  have hN0 : (0:ℝ) ≤ (N : ℝ) / d := by positivity
  have h4 : (1:ℝ) ≤ 4 / η := by
    rw [le_div_iff₀ hη]
    linarith
  have hexp : (d : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤ Real.exp d :=
    Real.pow_div_factorial_le_exp (x := (d : ℝ)) hdpos.le (d - 1)
  have hfac : (0:ℝ) < ((d - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hmain : (N : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤ (4 / η) ^ d * Real.exp d := by
    have heq : (N : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) =
        ((N : ℝ) / d) ^ (d - 1) * ((d : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    rw [heq]
    have hpow : ((N : ℝ) / d) ^ (d - 1) ≤ (4 / η) ^ d :=
      (pow_le_pow_left₀ hN0 hNle _).trans (pow_le_pow_right₀ h4 (Nat.sub_le _ _))
    exact mul_le_mul hpow hexp (by positivity) (by positivity)
  calc ((latticeGrid ι η).card : ℝ) ≤ ((N.choose (d - 1) : ℕ) : ℝ) := by
        rw [← hc2]
        exact_mod_cast hc1
    _ ≤ (4 / η) ^ d * Real.exp d := hc3.trans hmain
    _ = (4 * Real.exp 1 / η) ^ d := by
        rw [show 4 * Real.exp 1 / η = (4 / η) * Real.exp 1 by ring, mul_pow, Real.exp_one_pow]

end DP6

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    (∀ g ∈ latticeGrid ι η, IsDist g) ∧
    (∀ w : ι → ℝ, IsDist w → ∃ g ∈ latticeGrid ι η, ∑ i, |w i - g i| ≤ η) ∧
    ((latticeGrid ι η).card : ℝ) ≤ (4 * Real.exp 1 / η) ^ Fintype.card ι ∧
    (∀ 𝒜 : Finset ι, ∀ qstar ∈ 𝒜, ∀ w : ι → ℝ, IsDist w → (∀ i, i ∉ 𝒜 → w i = 0) →
      roundToFace η 𝒜 qstar w ∈ latticeGrid ι η ∧ (∀ i, i ∉ 𝒜 → roundToFace η 𝒜 qstar w i = 0) ∧
      ∑ i, |w i - roundToFace η 𝒜 qstar w i| ≤ η) := by
  refine ⟨?_, ?_, DP6.card_bound η hη hη1, fun 𝒜 qstar hq w hw hs => DP6.face η hη 𝒜 qstar hq w hw hs⟩
  · intro g hg
    unfold latticeGrid at hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hg
    have hk' := (Finset.mem_filter.1 hk).2
    have hnpos := DP6.gridN_pos (ι := ι) η hη
    refine ⟨fun i => by positivity, ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, hk', div_self hnpos.ne']
  · intro w hw
    obtain ⟨q0⟩ := ‹Nonempty ι›
    have := DP6.face η hη Finset.univ q0 (Finset.mem_univ _) w hw (fun i hi => absurd (Finset.mem_univ i) hi)
    exact ⟨_, this.1, this.2.2⟩
