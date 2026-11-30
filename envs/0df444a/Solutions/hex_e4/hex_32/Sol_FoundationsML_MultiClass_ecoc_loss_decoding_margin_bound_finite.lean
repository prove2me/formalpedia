-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_loss_decoding_margin_bound_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:56:33.291128+00:00
-- url     : https://prove2.me/submissions/4907ca4c-4ef1-43e1-8ca9-ec1d9f940348

import Mathlib
import Theorems.hex_71.hex_75.Thm_MohriFoML_OnlineToBatch_hoeffding_lemma
import Theorems.hex_5e.hex_48.Thm_FoundationsML_MultiClass_empirical_frequency_lower_tail
import Theorems.hex_e2.hex_12.Thm_FoundationsML_MultiClass_ecoc_margin_vote_scale_discretization

open MeasureTheory

namespace AT3Aux

theorem hoeff_fin {ι : Type*} (s : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i = 1) (Z : ι → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hZ : ∀ i ∈ s, lo ≤ Z i ∧ Z i ≤ hi) (hmean : ∑ i ∈ s, q i * Z i = 0) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ s, q i * Real.exp (t * Z i) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace s := ⊤
  have hsum : ∑ i : s, ENNReal.ofReal (q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : s) _ => hq i i.2)]
    rw [Finset.sum_coe_sort s (fun i => q i), hs, ENNReal.ofReal_one]
  let μ : Measure s := (PMF.ofFintype (fun i : s => ENNReal.ofReal (q i)) hsum).toMeasure
  have hint : ∀ g : ι → ℝ, ∫ i, g (i : ι) ∂μ = ∑ i ∈ s, q i * g i := by
    intro g
    rw [integral_fintype]
    swap; · exact Integrable.of_finite
    rw [← Finset.sum_coe_sort s (fun i => q i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 1
    simp only [μ, Measure.real]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i i.2)]
  have hH := MohriFoML.OnlineToBatch.hoeffding_lemma (μ := μ) (fun i : s => Z i) lo hi
    (measurable_from_top) (by rw [hint Z]; simpa using hmean) hlh (fun i => hZ i i.2) t ht
  rw [hint (fun i => Real.exp (t * Z i))] at hH
  exact hH

lemma lse_shift {ℓ : ℕ} (hℓ : 0 < ℓ) (η c : ℝ) (hη : 0 < η) (a b : Fin ℓ → ℝ)
    (hab : ∀ s, a s ≤ b s + c) :
    (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s)) ≤
      (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s)) + c := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hB : 0 < (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s) :=
    mul_pos (by positivity) (Finset.sum_pos (fun s _ => Real.exp_pos _) hne)
  have hA : 0 < (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s) :=
    mul_pos (by positivity) (Finset.sum_pos (fun s _ => Real.exp_pos _) hne)
  have hle : (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s) ≤
      Real.exp (η * c) * ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s)) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 1 / (ℓ : ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [hab s]
  have := Real.log_le_log hA hle
  rw [Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at this
  have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / η)
  calc (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * a s))
      ≤ 1 / η * (η * c + Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * b s))) := h2
    _ = _ := by field_simp; ring


lemma lemma5 {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1)
    (f g : Fin ℓ → ℝ) (hg : ∀ s, |g s| ≤ 1) (ε : ℝ) (hfg : ∀ s, |f s - g s| ≤ ε)
    (η η' : ℝ) (hη : 0 < η) (hη' : 0 < η')
    (h4 : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
      |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
        (-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (Mr s * fx s)))))| ≤ ε)
    (y : Y) :
    |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M y s * f s))))) -
        (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
          (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))))) -
      (1 / 2) * ((-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (M y s * g s))))) -
        (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
          (fun r => -(1 / η') * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(η' * (M r s * g s))))))| ≤ 2 * ε := by
  set nf : Y → ℝ := fun r =>
    -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))) with hnf
  set ng0 : Y → ℝ := fun r =>
    -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * g s)))) with hng0
  set ng : Y → ℝ := fun r =>
    -(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (M r s * g s)))) with hng
  -- Lipschitz in f at fixed scale
  have hlip : ∀ r, |nf r - ng0 r| ≤ ε := by
    intro r
    have hrw : ∀ u : Fin ℓ → ℝ, (∑ s, Real.exp (-(η * (M r s * u s)))) =
        ∑ s, Real.exp (η * (-(M r s * u s))) := fun u =>
      Finset.sum_congr rfl fun s _ => by ring_nf
    have k : ∀ s, |M r s * f s - M r s * g s| ≤ ε := by
      intro s
      rw [← mul_sub, abs_mul]
      calc |M r s| * |f s - g s| ≤ 1 * ε :=
            mul_le_mul (hM r s) (hfg s) (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have a1 := lse_shift hℓ η ε hη (fun s => -(M r s * f s)) (fun s => -(M r s * g s))
      (fun s => by have := abs_le.1 (k s); linarith)
    have a2 := lse_shift hℓ η ε hη (fun s => -(M r s * g s)) (fun s => -(M r s * f s))
      (fun s => by have := abs_le.1 (k s); linarith)
    simp only [hnf, hng0, hrw]
    rw [abs_le]; constructor <;> linarith
  have hscale : ∀ r, |ng0 r - ng r| ≤ ε := fun r => h4 (M r) g (hM r) hg
  have hall : ∀ r, |nf r - ng r| ≤ 2 * ε := by
    intro r
    calc |nf r - ng r| = |(nf r - ng0 r) + (ng0 r - ng r)| := by ring_nf
      _ ≤ |nf r - ng0 r| + |ng0 r - ng r| := abs_add_le _ _
      _ ≤ ε + ε := add_le_add (hlip r) (hscale r)
      _ = 2 * ε := by ring
  have hne := Finset.univ_nontrivial.erase_nonempty (a := y) (s := (Finset.univ : Finset Y))
  have hsup1 : (Finset.univ.erase y).sup' hne nf ≤ (Finset.univ.erase y).sup' hne ng + 2 * ε := by
    apply Finset.sup'_le
    intro r hr
    have := (abs_le.1 (hall r)).2
    have h2 := Finset.le_sup' ng hr
    linarith
  have hsup2 : (Finset.univ.erase y).sup' hne ng ≤ (Finset.univ.erase y).sup' hne nf + 2 * ε := by
    apply Finset.sup'_le
    intro r hr
    have := (abs_le.1 (hall r)).1
    have h2 := Finset.le_sup' nf hr
    linarith
  have hy := abs_le.1 (hall y)
  change |(1 / 2) * (nf y - (Finset.univ.erase y).sup' hne nf) -
    (1 / 2) * (ng y - (Finset.univ.erase y).sup' hne ng)| ≤ 2 * ε
  rw [abs_le]; constructor <;> linarith


lemma sum_prod_pow {J : Type*} [Fintype J] (N : ℕ) (φ : J → ℝ) :
    ∑ g : Fin N → J, ∏ k, φ (g k) = (∑ j, φ j) ^ N := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

/-- one-sided Hoeffding tail for an average of `N` i.i.d. draws from a finite distribution -/
lemma tail {J : Type*} [Fintype J] (N : ℕ) (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j)
    (hα1 : ∑ j, α j = 1) (Z : J → ℝ) (lo : ℝ) (hZ : ∀ j, lo ≤ Z j ∧ Z j ≤ lo + 2)
    (hmean : ∑ j, α j * Z j = 0) (ε : ℝ) (hε : 0 < ε) :
    ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (-(N * ε ^ 2 / 2)) := by
  have hH := hoeff_fin (Finset.univ : Finset J) α (fun j _ => hα0 j) hα1 Z lo (lo + 2)
    (by linarith) (fun j _ => hZ j) hmean ε hε
  have hH' : ∑ j, α j * Real.exp (ε * Z j) ≤ Real.exp (ε ^ 2 / 2) := by
    convert hH using 2; ring
  have hind : ∀ g : Fin N → J, (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (ε * (∑ k, Z (g k) - N * ε)) := by
    intro g
    split_ifs with h
    · rw [← Real.exp_zero]; apply Real.exp_le_exp.2
      exact mul_nonneg hε.le (by linarith)
    · exact (Real.exp_pos _).le
  calc ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0)
      ≤ ∑ g : Fin N → J, (∏ k, α (g k)) * Real.exp (ε * (∑ k, Z (g k) - N * ε)) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hind g)
          (Finset.prod_nonneg fun k _ => hα0 _)
    _ = Real.exp (-(N * ε ^ 2)) * ∑ g : Fin N → J, ∏ k, (α (g k) * Real.exp (ε * Z (g k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        rw [show ε * (∑ k, Z (g k) - N * ε) = ∑ k, ε * Z (g k) + -(N * ε ^ 2) by
          rw [← Finset.mul_sum]; ring, Real.exp_add]
        ring
    _ = Real.exp (-(N * ε ^ 2)) * (∑ j, α j * Real.exp (ε * Z j)) ^ N := by
        rw [sum_prod_pow N (fun j => α j * Real.exp (ε * Z j))]
    _ ≤ Real.exp (-(N * ε ^ 2)) * Real.exp (ε ^ 2 / 2) ^ N := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hα0 j) (Real.exp_pos _).le) hH' N
    _ = Real.exp (-(N * ε ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring


noncomputable def nu (ℓ : ℕ) (η : ℝ) (Mr F : Fin ℓ → ℝ) : ℝ :=
  -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * F s))))

noncomputable def marg {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] (ℓ : ℕ)
    (M : Y → Fin ℓ → ℝ) (η : ℝ) (F : Fin ℓ → ℝ) (y : Y) : ℝ :=
  (1 / 2) * (nu ℓ η (M y) F - (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
    (fun r => nu ℓ η (M r) F))

lemma pt {Y J : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] [Fintype J]
    {ℓ N : ℕ} (hℓ : 0 < ℓ) (hN : 0 < N)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1) (y : Y)
    (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j) (hα1 : ∑ j, α j = 1)
    (h : J → Fin ℓ → ℝ) (hh : ∀ j s, h j s = 1 ∨ h j s = -1)
    (ε η η' : ℝ) (hε : 0 < ε) (hη : 0 < η) (hη' : 0 < η')
    (h4 : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
      |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
        (-(1 / η') * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η' * (Mr s * fx s)))))| ≤ ε) :
    ∑ g : Fin N → J, (∏ k, α (g k)) *
      (if 2 * ε < |marg ℓ M η (fun s => ∑ j, α j * h j s) y -
          marg ℓ M η' (fun s => (1 / (N : ℝ)) * ∑ k, h (g k) s) y| then (1 : ℝ) else 0) ≤
      2 * ℓ * Real.exp (-(N * ε ^ 2 / 2)) := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set F : Fin ℓ → ℝ := fun s => ∑ j, α j * h j s with hF
  set G : (Fin N → J) → Fin ℓ → ℝ := fun g s => (1 / (N : ℝ)) * ∑ k, h (g k) s with hG
  have hhb : ∀ j s, |h j s| ≤ 1 := fun j s => by rcases hh j s with e | e <;> simp [e]
  have hGb : ∀ g s, |G g s| ≤ 1 := by
    intro g s
    simp only [hG]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / N)]
    calc 1 / (N : ℝ) * |∑ k, h (g k) s| ≤ 1 / N * ∑ k : Fin N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => hhb _ _)) (by positivity)
      _ = 1 := by simp; field_simp
  set Z : Fin ℓ → J → ℝ := fun s j => h j s - F s with hZ
  set up : (Fin N → J) → Fin ℓ → ℝ :=
    fun g s => if N * ε < ∑ k, Z s (g k) then 1 else 0 with hup
  set dn : (Fin N → J) → Fin ℓ → ℝ :=
    fun g s => if N * ε < ∑ k, (fun j => -Z s j) (g k) then 1 else 0 with hdn
  have hnn : ∀ g s, 0 ≤ up g s + dn g s := by
    intro g s; simp only [hup, hdn]; split_ifs <;> norm_num
  have hind : ∀ g, (if 2 * ε < |marg ℓ M η F y - marg ℓ M η' (G g) y| then (1 : ℝ) else 0) ≤
      ∑ s, (up g s + dn g s) := by
    intro g
    split_ifs with hi
    · by_contra hc
      push Not at hc
      have hall : ∀ s, |F s - G g s| ≤ ε := by
        intro s
        by_contra hs
        push Not at hs
        have hdiff : ∑ k, Z s (g k) = N * (G g s - F s) := by
          simp only [hG, hZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp
        have hone : 1 ≤ up g s + dn g s := by
          rcases lt_abs.1 hs with h1 | h1
          · have : N * ε < ∑ k, (fun j => -Z s j) (g k) := by
              simp only [Finset.sum_neg_distrib]
              rw [hdiff]; nlinarith
            simp only [hdn, if_pos this]
            have : 0 ≤ up g s := by simp only [hup]; split_ifs <;> norm_num
            linarith
          · have : N * ε < ∑ k, Z s (g k) := by
              rw [hdiff]; nlinarith
            simp only [hup, if_pos this]
            have : 0 ≤ dn g s := by simp only [hdn]; split_ifs <;> norm_num
            linarith
        have := Finset.single_le_sum (fun s' _ => hnn g s') (Finset.mem_univ s)
        linarith
      have h5 := lemma5 ℓ hℓ M hM F (G g) (hGb g) ε hall η η' hη hη' h4 y
      change |marg ℓ M η F y - marg ℓ M η' (G g) y| ≤ 2 * ε at h5
      linarith
    · exact Finset.sum_nonneg fun s _ => hnn g s
  set w : (Fin N → J) → ℝ := fun g => ∏ k, α (g k) with hw
  have hw0 : ∀ g, 0 ≤ w g := fun g => Finset.prod_nonneg fun k _ => hα0 _
  have hmeanZ : ∀ s, ∑ j, α j * Z s j = 0 := by
    intro s
    simp only [hZ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα1, one_mul, hF]
    ring
  calc ∑ g, w g * (if 2 * ε < |marg ℓ M η F y - marg ℓ M η' (G g) y| then (1 : ℝ) else 0)
      ≤ ∑ g, w g * ∑ s, (up g s + dn g s) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hind g) (hw0 g)
    _ = ∑ s, (∑ g, w g * up g s + ∑ g, w g * dn g s) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm]
    _ ≤ ∑ s : Fin ℓ, (Real.exp (-(N * ε ^ 2 / 2)) + Real.exp (-(N * ε ^ 2 / 2))) := by
        refine Finset.sum_le_sum fun s _ => add_le_add ?_ ?_
        · exact tail N α hα0 hα1 (Z s) (-1 - F s)
            (fun j => by have := abs_le.1 (hhb j s); simp only [hZ]; constructor <;> linarith)
            (hmeanZ s) ε hε
        · exact tail N α hα0 hα1 (fun j => -Z s j) (-1 + F s)
            (fun j => by have := abs_le.1 (hhb j s); simp only [hZ]; constructor <;> linarith)
            (by simp only [mul_neg, Finset.sum_neg_distrib, hmeanZ, neg_zero]) ε hε
    _ = 2 * ℓ * Real.exp (-(N * ε ^ 2 / 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end AT3Aux

open MeasureTheory Finset in
theorem solution {X Y J : Type*} [MeasurableSpace X] [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype J] [Nonempty J]
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1)
    (h : J → X → Fin ℓ → ℝ) (hh : ∀ j x s, h j x s = 1 ∨ h j x s = -1)
    (hmeas : ∀ j s, Measurable fun x => h j x s)
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (θ : ℝ) (hθ : 0 < θ) (δ : ℝ) (hδ : 0 < δ) :
    let nuS : ℝ → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → ℝ := fun η Mr F =>
      -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * F s))))
    let margS : ℝ → (Fin ℓ → ℝ) → Y → ℝ := fun η F y =>
      (1 / 2) * (nuS η (M y) F - (univ.erase y).sup' univ_nontrivial.erase_nonempty
        (fun r => nuS η (M r) F))
    ∃ E : Set (Fin m → X × Y), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ η : ℝ, 0 < η → ∀ α : J → ℝ, (∀ j, 0 ≤ α j) → ∑ j, α j = 1 →
        D.real {z | margS η (fun s => ∑ j, α j * h j z.1 s) z.2 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            margS η (fun s => ∑ j, α j * h j (S i).1 s) (S i).2 ≤ θ).card : ℝ) +
          4 * ℓ * Real.exp (-(N * (θ / 4) ^ 2 / 2)) +
          Real.sqrt (Real.log (⌈Real.log ℓ / (2 * (θ / 4) ^ 2)⌉₊ * Fintype.card J ^ N / δ) /
            (2 * m)) := by
  intro nuS margS
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hℓ0 : 0 < ℓ := by omega
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  set I : ℕ := ⌈Real.log ℓ / (2 * (θ / 4) ^ 2)⌉₊ with hI
  have hI1 : 1 ≤ I := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))
  set ηk : Fin I → ℝ := fun k => Real.log ℓ / ((((k : ℕ) + 1 : ℕ) : ℝ) * (θ / 4)) with hηk
  have hηk0 : ∀ k, 0 < ηk k := fun k => by simp only [hηk]; positivity
  set g : (Fin N → J) → X → Fin ℓ → ℝ := fun v x s => (1 / (N : ℝ)) * ∑ k, h (v k) x s with hg
  have hgm : ∀ v s, Measurable fun x => g v x s := fun v s =>
    (Finset.measurable_sum _ fun k _ => hmeas (v k) s).const_mul _
  have marg_meas : ∀ (η' : ℝ) (G : X → Fin ℓ → ℝ), (∀ s, Measurable fun x => G x s) →
      Measurable fun z : X × Y => AT3Aux.marg ℓ M η' (G z.1) z.2 := by
    intro η' G hG
    have hnu : ∀ r, Measurable fun x => AT3Aux.nu ℓ η' (M r) (G x) := by
      intro r
      simp only [AT3Aux.nu]
      refine Measurable.const_mul ?_ _
      refine Real.measurable_log.comp ?_
      refine Measurable.const_mul ?_ _
      exact Finset.measurable_sum _ fun s _ =>
        Real.measurable_exp.comp (((hG s).const_mul _).const_mul _).neg
    apply measurable_from_prod_countable_left
    intro y
    simp only [AT3Aux.marg]
    refine Measurable.const_mul ((hnu y).sub ?_) _
    have hs := Finset.measurable_sup' (univ_nontrivial.erase_nonempty (a := y))
      (f := fun r x => AT3Aux.nu ℓ η' (M r) (G x)) (fun r _ => hnu r)
    have e : (fun x => (univ.erase y).sup' univ_nontrivial.erase_nonempty
        (fun r => AT3Aux.nu ℓ η' (M r) (G x))) =
        (univ.erase y).sup' univ_nontrivial.erase_nonempty (fun r x => AT3Aux.nu ℓ η' (M r) (G x)) := by
      funext x; rw [Finset.sup'_apply]
    rw [e]; exact hs
  set B : (Fin N → J) × Fin I → Set (X × Y) :=
    fun p => {z | AT3Aux.marg ℓ M (ηk p.2) (g p.1 z.1) z.2 ≤ θ / 2} with hB
  have hBm : ∀ p, MeasurableSet (B p) := fun p =>
    measurableSet_le (marg_meas _ _ (hgm p.1)) measurable_const
  set K : ℝ := (I : ℝ) * Fintype.card J ^ N with hK
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ I := by exact_mod_cast hI1
    have h2 : (1 : ℝ) ≤ (Fintype.card J : ℝ) ^ N :=
      one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    nlinarith
  set ε : ℝ := Real.sqrt (Real.log (K / δ) / (2 * m)) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  set μ := Measure.pi fun _ : Fin m => D with hμ
  set Bad : (Fin N → J) × Fin I → Set (Fin m → X × Y) := fun p =>
    {S | (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B p).card : ℝ) + ε ≤
      D.real (B p)} with hBad
  have hBadm : ∀ p, MeasurableSet (Bad p) := by
    intro p
    have e : (fun S : Fin m → X × Y =>
        (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B p).card : ℝ) + ε) =
        fun S => (1 / (m : ℝ)) * ∑ i, (B p).indicator (fun _ => (1 : ℝ)) (S i) + ε := by
      funext S
      rw [natCast_card_filter]
      congr 2
    have hf : Measurable fun S : Fin m → X × Y =>
        (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B p).card : ℝ) + ε := by
      rw [e]
      exact ((Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator (hBm p)).comp (measurable_pi_apply i)).const_mul _).add
          measurable_const
    exact measurableSet_le hf measurable_const
  refine ⟨(⋃ p, Bad p)ᶜ, (MeasurableSet.iUnion hBadm).compl, ?_, ?_⟩
  · rw [measureReal_compl (MeasurableSet.iUnion hBadm), probReal_univ]
    have hU : μ.real (⋃ p, Bad p) ≤ K * Real.exp (-2 * m * ε ^ 2) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have hp : ∀ p, μ.real (Bad p) ≤ Real.exp (-2 * m * ε ^ 2) := fun p =>
        FoundationsML.MultiClass.empirical_frequency_lower_tail D (B p) (hBm p) m hm ε hε0
      refine (sum_le_sum fun p _ => hp p).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, hK]
      push_cast; ring
    rcases le_or_gt δ K with hδK | hδK
    · have hlog : 0 ≤ Real.log (K / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
      have hε2 : ε ^ 2 = Real.log (K / δ) / (2 * m) := by
        rw [hε, Real.sq_sqrt (by positivity)]
      have hexp : K * Real.exp (-2 * m * ε ^ 2) = δ := by
        rw [hε2, show -2 * (m : ℝ) * (Real.log (K / δ) / (2 * m)) = -Real.log (K / δ) by
          field_simp, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
      linarith
    · have : 0 ≤ μ.real (⋃ p, Bad p) := measureReal_nonneg
      have : μ.real (⋃ p, Bad p) ≤ 1 := measureReal_le_one
      linarith
  · intro S hS η hη α hα0 hα1
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hS
    set e := Real.exp (-(N * (θ / 4) ^ 2 / 2)) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hθ4 : (0 : ℝ) < θ / 4 := by positivity
    obtain ⟨i, hi1, hiI, h4⟩ :=
      FoundationsML.MultiClass.ecoc_margin_vote_scale_discretization ℓ hℓ (θ / 4) hθ4 η hη
    set k : Fin I := ⟨i - 1, by omega⟩ with hk
    have hηkk : ηk k = Real.log ℓ / (i * (θ / 4)) := by
      simp only [hηk, hk]
      rw [Nat.sub_add_cancel hi1]
    have h4' : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
        |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
          (-(1 / ηk k) * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-(ηk k * (Mr s * fx s)))))| ≤ θ / 4 := by
      rw [hηkk]; exact h4
    set fa : X → Fin ℓ → ℝ := fun x s => ∑ j, α j * h j x s with hfa
    have fa_meas : ∀ s, Measurable fun x => fa x s := fun s =>
      Finset.measurable_sum _ fun j _ => (hmeas j s).const_mul _
    set w : (Fin N → J) → ℝ := fun v => ∏ k, α (v k) with hw
    have hw0 : ∀ v, 0 ≤ w v := fun v => prod_nonneg fun k _ => hα0 _
    have hw1 : ∑ v, w v = 1 := by
      have hp : ∑ v : Fin N → J, ∏ k, α (v k) = (∑ j, α j) ^ N := by
        rw [Finset.sum_pow', Fintype.piFinset_univ]
      rw [hw, hp, hα1, one_pow]
    -- pointwise Chernoff bound
    have hptz : ∀ z : X × Y, ∑ v, w v *
        (if 2 * (θ / 4) < |AT3Aux.marg ℓ M η (fa z.1) z.2 -
          AT3Aux.marg ℓ M (ηk k) (g v z.1) z.2| then (1 : ℝ) else 0) ≤ 2 * ℓ * e :=
      fun z => AT3Aux.pt hℓ0 hN M hM z.2 α hα0 hα1 (fun j s => h j z.1 s)
        (fun j s => hh j z.1 s) (θ / 4) η (ηk k) hθ4 hη (hηk0 k) h4'
    have hgood : ∀ v, D.real (B (v, k)) ≤
        (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B (v, k)).card : ℝ) + ε := by
      intro v
      have hnb := hS (v, k)
      simp only [hBad, Set.mem_ofPred_eq, not_le] at hnb
      exact hnb.le
    -- step 1
    have hA0m : MeasurableSet {z : X × Y | AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ 0} :=
      measurableSet_le (marg_meas _ _ fa_meas) measurable_const
    have hpt1 : ∀ z, {z : X × Y | AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ 0}.indicator
        (fun _ => (1 : ℝ)) z ≤ ∑ v, w v * (B (v, k)).indicator (fun _ => (1 : ℝ)) z + 2 * ℓ * e := by
      intro z
      by_cases hz : AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ 0
      · have hsplit : ∀ v, w v * (B (v, k)).indicator (fun _ => (1 : ℝ)) z ≥
            w v - w v * (if 2 * (θ / 4) < |AT3Aux.marg ℓ M η (fa z.1) z.2 -
              AT3Aux.marg ℓ M (ηk k) (g v z.1) z.2| then (1 : ℝ) else 0) := by
          intro v
          by_cases hA : z ∈ B (v, k)
          · rw [Set.indicator_of_mem hA]
            have : 0 ≤ w v * (if 2 * (θ / 4) < |AT3Aux.marg ℓ M η (fa z.1) z.2 -
                AT3Aux.marg ℓ M (ηk k) (g v z.1) z.2| then (1 : ℝ) else 0) :=
              mul_nonneg (hw0 v) (by split_ifs <;> norm_num)
            linarith
          · rw [Set.indicator_of_notMem hA]
            have hA' : θ / 2 < AT3Aux.marg ℓ M (ηk k) (g v z.1) z.2 := lt_of_not_ge hA
            rw [if_pos (by rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _))]
            linarith
        rw [Set.indicator_of_mem (show z ∈ {z : X × Y | AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ 0} from hz)]
        have := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin N → J))) => hsplit v
        simp only [sum_sub_distrib, hw1] at this
        have := hptz z
        linarith
      · rw [Set.indicator_of_notMem
          (show z ∉ {z : X × Y | AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ 0} from hz)]
        exact add_nonneg (sum_nonneg fun v _ => mul_nonneg (hw0 v)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity)
    have hstep1 : D.real {z : X × Y | AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ 0} ≤
        ∑ v, w v * D.real (B (v, k)) + 2 * ℓ * e := by
      have hi : ∀ (A : Set (X × Y)), MeasurableSet A →
          Integrable (A.indicator (1 : X × Y → ℝ)) D := fun A hA =>
        (integrable_const (1 : ℝ)).indicator hA
      have hsumi : Integrable (fun z => ∑ v, w v * (B (v, k)).indicator (1 : X × Y → ℝ) z) D :=
        integrable_finsetSum _ fun v _ => (hi _ (hBm _)).const_mul (w v)
      have h1 : ∫ z, {z : X × Y | AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ 0}.indicator
            (1 : X × Y → ℝ) z ∂D ≤
          ∫ z, (∑ v, w v * (B (v, k)).indicator (1 : X × Y → ℝ) z + 2 * ℓ * e) ∂D :=
        integral_mono (hi _ hA0m) (hsumi.add (integrable_const _)) (fun z => hpt1 z)
      rw [integral_indicator_one hA0m, integral_add hsumi (integrable_const _),
        integral_finsetSum _ (fun v _ => (hi _ (hBm _)).const_mul (w v)), integral_const,
        probReal_univ, one_smul] at h1
      simp only [integral_const_mul, integral_indicator_one (hBm _)] at h1
      exact h1
    -- step 3
    have hpt3 : ∀ z : X × Y, ∑ v, w v * (if z ∈ B (v, k) then (1 : ℝ) else 0) ≤
        (if AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ θ then (1 : ℝ) else 0) + 2 * ℓ * e := by
      intro z
      by_cases hz : AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ θ
      · rw [if_pos hz]
        have : ∑ v, w v * (if z ∈ B (v, k) then (1 : ℝ) else 0) ≤ ∑ v, w v :=
          sum_le_sum fun v _ => by
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact hw0 v
        rw [hw1] at this
        have : 0 ≤ 2 * (ℓ : ℝ) * e := by positivity
        linarith
      · rw [if_neg hz, zero_add]
        push Not at hz
        refine le_trans (sum_le_sum fun v _ => ?_) (hptz z)
        apply mul_le_mul_of_nonneg_left _ (hw0 v)
        by_cases hA : z ∈ B (v, k)
        · rw [if_pos hA]
          have hA' : AT3Aux.marg ℓ M (ηk k) (g v z.1) z.2 ≤ θ / 2 := hA
          rw [if_pos (lt_of_lt_of_le (by linarith) (le_abs_self _))]
        · rw [if_neg hA]; split_ifs <;> norm_num
    have hstep3 : ∑ v, w v * ((1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B (v, k)).card : ℝ)) ≤
        (1 / (m : ℝ)) * ((univ.filter fun i =>
          AT3Aux.marg ℓ M η (fa (S i).1) (S i).2 ≤ θ).card : ℝ) + 2 * ℓ * e := by
      simp only [natCast_card_filter]
      have : ∑ v, w v * ((1 / (m : ℝ)) * ∑ i, (if S i ∈ B (v, k) then (1 : ℝ) else 0)) =
          (1 / (m : ℝ)) * ∑ i, ∑ v, w v * (if S i ∈ B (v, k) then (1 : ℝ) else 0) := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring
      rw [this]
      have h2 : ∑ i, ∑ v, w v * (if S i ∈ B (v, k) then (1 : ℝ) else 0) ≤
          ∑ i : Fin m, ((if AT3Aux.marg ℓ M η (fa (S i).1) (S i).2 ≤ θ then (1 : ℝ) else 0) +
            2 * ℓ * e) :=
        sum_le_sum fun i _ => hpt3 (S i)
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.2 hmR).le
      rw [mul_add, ← mul_assoc, one_div_mul_cancel hmR.ne', one_mul] at h3
      exact h3
    have hstep2 : ∑ v, w v * D.real (B (v, k)) ≤
        ∑ v, w v * ((1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B (v, k)).card : ℝ)) + ε := by
      calc ∑ v, w v * D.real (B (v, k))
          ≤ ∑ v, w v * ((1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B (v, k)).card : ℝ) + ε) :=
            sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hgood v) (hw0 v)
        _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
    change D.real {z : X × Y | AT3Aux.marg ℓ M η (fa z.1) z.2 ≤ 0} ≤
      (1 / (m : ℝ)) * ((univ.filter fun i =>
        AT3Aux.marg ℓ M η (fa (S i).1) (S i).2 ≤ θ).card : ℝ) + 4 * ℓ * e + ε
    linarith
