-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec6_4_large_atom
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:32:20.473947+00:00
-- url     : https://prove2.me/submissions/987c341a-3999-401f-bb25-2fb31a40ff5f

import Theorems.hex_86.hex_ac.Thm_IdentityTesting39_ExactRadius_eq_7_tv_branches
import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments
import Theorems.hex_f3.hex_ca.Thm_IdentityTesting39_ExactRadius_eq_3_scaling
import Theorems.hex_bb.hex_b0.Thm_IdentityTesting39_ExactRadius_eq_4_baseline
import Theorems.hex_66.hex_98.Thm_IdentityTesting39_ExactRadius_sec4_upper_test
import Theorems.hex_84.hex_36.Thm_IdentityTesting39_ExactRadius_sec6_1_comparison
import Theorems.hex_65.hex_d0.Thm_IdentityTesting39_ExactRadius_sec6_head_prior
import Theorems.hex_ae.hex_fd.Thm_IdentityTesting39_ExactRadius_sec10_prior_bound

open MeasureTheory
open scoped ENNReal
open IdentityTesting39.ExactRadius

namespace GlueH

lemma tv_le_one {ι : Type} [Fintype ι] (p q : ι → ℝ) (hp : ProbabilityVector p)
    (hq : ProbabilityVector q) : FoundationsRL.GeneralDM.totalVariationDiscrete p q ≤ 1 := by
  unfold FoundationsRL.GeneralDM.totalVariationDiscrete
  have h1 : ∑ y, |p y - q y| ≤ ∑ y, (p y + q y) := Finset.sum_le_sum fun y _ => by
    have := hp.1 y; have := hq.1 y; rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib, hp.2, hq.2] at h1
  linarith

lemma eps_lt_one {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ) (hq : ProbabilityVector q)
    (hε : StrictRadius q ε) : ε < 1 := by
  obtain ⟨_, p, hp, hlt⟩ := hε
  exact lt_of_lt_of_le hlt (tv_le_one p q hp hq)

lemma nonempty_of_pos {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ)
    (B : Branch ι) (h : 0 < programValue q ε n B) : (feasibleMoments q ε B).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  simp [programValue, hne] at h

lemma le_pv {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (B : Branch ι)
    (L : ℝ) (hne : (feasibleMoments q ε B).Nonempty)
    (h : ∀ x ∈ feasibleMoments q ε B, L ≤ objective q B n x) : L ≤ programValue q ε n B :=
  le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma e_le_r (q r w e d : ℝ) (hq : 0 ≤ q) (h : ScalarMoments q r w e d) : e ≤ r := by
  obtain ⟨μ, hμ, hsupp, hr, -, he, -⟩ := h
  rw [hr, he]
  have hint : Integrable (fun u : ℝ => u) μ := by
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [hsupp] with u hu
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun u => by simp
  · exact hint
  · filter_upwards [hsupp] with u hu
    exact max_le (by linarith) hu.1

lemma tri_nonneg (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ triangularCost q r :=
  div_nonneg (sq_nonneg _) (by linarith)

lemma tail_cs {ι : Type} (s : Finset ι) (q r : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, (r i - q i))^2 ≤ (∑ i ∈ s, triangularCost (q i) (r i)) * ∑ i ∈ s, (r i + q i) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => tri_nonneg _ _ (hq i hi) (hr i hi))
    (fun i hi => by linarith [hq i hi, hr i hi])
  intro i hi
  have h1 := hq i hi; have h2 := hr i hi
  rcases eq_or_lt_of_le (add_nonneg h2 h1) with h | h
  · have hr0 : r i = 0 := by linarith
    have hq0 : q i = 0 := by linarith
    rw [hr0, hq0]; simp
  · unfold triangularCost
    rw [div_mul_cancel₀ _ h.ne']

lemma meanCost_lb_excess {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (hq : ProbabilityVector q) (hα : 2*(1 - q i₀) < ε) (x : MomentFamily ι)
    (hx : x ∈ feasibleMoments q ε (.excess i₀)) : ε/6 ≤ meanCost q x := by
  obtain ⟨hmom, hr0, -, -, hrad⟩ := hx
  have hrad' : ε ≤ ∑ i ∈ Finset.univ.erase i₀, x i 2 := hrad
  have hβ : ε ≤ ∑ i ∈ Finset.univ.erase i₀, x i 0 :=
    le_trans hrad' (Finset.sum_le_sum fun i hi =>
      e_le_r (q i) _ _ _ _ (hq.1 i) (hmom i hi))
  have hαs : ∑ i ∈ Finset.univ.erase i₀, q i = 1 - q i₀ := by
    rw [← hq.2, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]; ring
  have hcs := tail_cs (Finset.univ.erase i₀) q (fun i => x i 0) (fun i _ => hq.1 i)
    (fun i _ => hr0 i)
  have hM : ∑ i ∈ Finset.univ.erase i₀, triangularCost (q i) (x i 0) ≤ meanCost q x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun i _ _ => tri_nonneg _ _ (hq.1 i) (hr0 i))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hαs] at hcs
  set β := ∑ i ∈ Finset.univ.erase i₀, x i 0
  set M := ∑ i ∈ Finset.univ.erase i₀, triangularCost (q i) (x i 0)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => tri_nonneg _ _ (hq.1 i) (hr0 i)
  have hα0 : 0 ≤ 1 - q i₀ := by linarith [hαs ▸ Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ.erase i₀) => hq.1 i)]
  have hε0 : 0 < ε := by linarith
  have hb : 0 < β := by linarith
  have h1 : (β/2)^2 ≤ (β - (1 - q i₀))^2 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  have h2 : M * (β + (1 - q i₀)) ≤ M * (3/2*β) := mul_le_mul_of_nonneg_left (by linarith) hM0
  have h3 : β/6 ≤ M := by nlinarith
  linarith

lemma far_one {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ) (π : Measure (ι → ℝ))
    (hπ : NormalizedPrior π)
    (h : ∀ᵐ p ∂π, ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q) :
    ENNReal.ofReal 1 ≤ farMass q ε π := by
  have := hπ.1
  rw [ENNReal.ofReal_one]
  unfold farMass
  set S := {p : ι → ℝ | ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q}
  have h0 : π Sᶜ = 0 := by
    rw [ae_iff] at h
    simpa [S, Set.compl_ofPred] using h
  calc (1 : ℝ≥0∞) = π Set.univ := measure_univ.symm
    _ ≤ π S + π Sᶜ := measure_univ_le_add_compl _
    _ = π S := by rw [h0, add_zero]

/-- vertex at i₀ is a probability vector with tail deficit ≥ ε places deficit tuple feasible -/
lemma deficit_nonempty {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (hq : ProbabilityVector q) (hε : 0 < ε) (hle : ε ≤ 1 - q i₀) :
    (feasibleMoments q ε (.deficit i₀)).Nonempty := by
  set p : ι → ℝ := fun i => if i = i₀ then 1 else 0
  have hp : ProbabilityVector p := by
    refine ⟨fun i => by simp only [p]; split_ifs <;> norm_num, ?_⟩
    simp [p]
  have hαs : ∑ i ∈ Finset.univ.erase i₀, q i = 1 - q i₀ := by
    rw [← hq.2, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]; ring
  obtain ⟨htv, hfeas, -⟩ := eq_7_tv_branches p q i₀ hp hq
  have hdef : ∑ i ∈ Finset.univ.erase i₀, max (q i - p i) 0 = 1 - q i₀ := by
    rw [← hαs]; apply Finset.sum_congr rfl; intro i hi
    have : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [p, this, hq.1 i]
  have hexc : ∑ i ∈ Finset.univ.erase i₀, max (p i - q i) 0 = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [p, this, hq.1 i]
  have hTV : ε ≤ FoundationsRL.GeneralDM.totalVariationDiscrete p q := by
    rw [htv, hdef, hexc]; exact le_trans hle (le_max_left _ _)
  rcases hfeas ε hTV with h | h
  · exfalso
    obtain ⟨-, -, -, -, hrad⟩ := h
    have hrad' : ε ≤ ∑ i ∈ Finset.univ.erase i₀, deterministicTuple q p (.excess i₀) i 2 := hrad
    have : ∑ i ∈ Finset.univ.erase i₀, deterministicTuple q p (.excess i₀) i 2 = 0 := by
      rw [← hexc]; apply Finset.sum_congr rfl; intro i hi
      simp [deterministicTuple, quadraticCoords, hi]
    linarith
  · exact ⟨_, h⟩

end GlueH

theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ →
      1/8 ≤ q i₀ → q i₀ < 1 →
      (∀ m ∈ admissibleSizes q ε, c*sampleRoot q ε i₀ ≤ (m : ℝ)) ∧
      (admissibleSizes q ε).Nonempty ∧
      (sampleComplexity q ε : ℝ) ≤ C*sampleRoot q ε i₀ := by
  obtain ⟨c1, C1, hc1, hC1, h4⟩ := eq_4_baseline
  obtain ⟨A, Jup, Jfixed, Cu, hA, hJup, hJf, hCu, -, hup⟩ := sec4_upper_test
  obtain ⟨j₀, K, hj₀, hK, h61⟩ := sec6_1_comparison
  obtain ⟨jh, hjh, hhead⟩ := sec6_head_prior
  obtain ⟨c10, hc10, h10⟩ := sec10_prior_bound 1 one_pos le_rfl
  set cs : ℝ := min 1 jh with hcs_def
  have hcs : 0 < cs := lt_min one_pos hjh
  have hcs1 : cs ≤ 1 := min_le_left _ _
  have hcsj : cs ≤ jh := min_le_right _ _
  set Λ : ℝ := max 6 (4/cs) with hΛ_def
  have hΛ6 : 6 ≤ Λ := le_max_left _ _
  have hΛc : 4/cs ≤ Λ := le_max_right _ _
  have hΛ0 : 0 < Λ := by linarith
  set δ : ℝ := min j₀ (1/K) with hδ_def
  have hδ : 0 < δ := lt_min hj₀ (by positivity)
  set lam : ℝ := 1 + Jfixed + Jfixed/δ with hlam_def
  have hlam1 : 1 ≤ lam := by have : 0 ≤ Jfixed/δ := by positivity
                             linarith
  have hlamJ : Jfixed ≤ lam := by have : 0 ≤ Jfixed/δ := by positivity
                                  linarith
  have hlamδ : Jfixed ≤ lam * δ := by
    have : lam * δ = δ + Jfixed*δ + Jfixed := by
      rw [hlam_def]; field_simp
    rw [this]; nlinarith
  refine ⟨min (c1/Λ) (c10*cs/2), Cu*(lam+1), by positivity, by positivity, ?_⟩
  intro ι _ _ q ε i₀ hq hε hL h8 h1
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := GlueH.eps_lt_one q ε hq hε
  obtain ⟨hleast, hRpos⟩ := eq_3_scaling.2.2 ι q ε i₀ hq hε hL h1
  set R := sampleRoot q ε i₀ with hR_def
  have hfun : ∀ n, functional q ε n i₀ = programValue q ε n (.excess i₀) := fun n => by
    unfold functional; rw [if_neg (not_lt.mpr h8)]
  have hR1 : 1/ε ≤ R := hleast.1.1
  have hFR : 1 ≤ programValue q ε R (.excess i₀) := (hfun R) ▸ hleast.1.2
  have hRge1 : 1 ≤ R := le_trans (by rw [le_div_iff₀ hε0]; linarith) hR1
  have hexc_ne : (feasibleMoments q ε (.excess i₀)).Nonempty :=
    GlueH.nonempty_of_pos q ε R _ (lt_of_lt_of_le one_pos hFR)
  have hreg : InRegime q (.excess i₀) := ⟨hL, h8, h1⟩
  have hreg' : InRegime q (.deficit i₀) := ⟨hL, h8, h1⟩
  have hsc := (eq_3_scaling.2.1 ι q ε (.excess i₀) hq hε hreg hexc_ne).2.2.2
  have hnot : ∀ n', 1/ε ≤ n' → n' < R → programValue q ε n' (.excess i₀) < 1 := by
    intro n' h1' h2'
    by_contra hc
    have hmem : n' ∈ rootSet q ε i₀ := ⟨h1', by rw [hfun]; linarith⟩
    exact absurd (hleast.2 hmem) (not_le.mpr h2')
  refine ⟨?_, ?_⟩
  · -- lower bound
    intro m hm
    have hlow := (h4 ι q ε hq hε).1 m hm
    by_cases hcase : R ≤ Λ/ε
    · calc min (c1/Λ) (c10*cs/2) * R ≤ (c1/Λ) * R :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hRpos.le
        _ ≤ (c1/Λ) * (Λ/ε) := mul_le_mul_of_nonneg_left hcase (by positivity)
        _ = c1/ε := by field_simp
        _ ≤ m := hlow
    · push Not at hcase
      -- the radius is at most twice the tail mass
      have hα : ε ≤ 2*(1 - q i₀) := by
        by_contra hc
        push Not at hc
        have hpv : 1 ≤ programValue q ε (6/ε) (.excess i₀) := by
          apply GlueH.le_pv q ε _ _ _ hexc_ne
          intro x hx
          have hmc := GlueH.meanCost_lb_excess q ε i₀ hq hc x hx
          calc (1:ℝ) = 6/ε * (ε/6) := by field_simp
            _ ≤ 6/ε * meanCost q x := mul_le_mul_of_nonneg_left hmc (by positivity)
            _ ≤ objective q (.excess i₀) (6/ε) x := le_max_left _ _
        have hmem : 6/ε ∈ rootSet q ε i₀ :=
          ⟨div_le_div_of_nonneg_right (by norm_num) hε0.le, by rw [hfun]; exact hpv⟩
        have := hleast.2 hmem
        have : 6/ε ≤ Λ/ε := div_le_div_of_nonneg_right hΛ6 hε0.le
        linarith
      set n' := R/2 with hn'def
      have hn'1 : 1/ε ≤ n' := by
        have : Λ/ε / 2 ≥ 1/ε := by
          rw [ge_iff_le, div_div, le_div_iff₀ (by positivity)]
          field_simp; linarith
        show 1/ε ≤ R/2; linarith
      have hn'pos : 0 < n' := by positivity
      have hpv' : programValue q ε n' (.excess i₀) < 1 := hnot n' hn'1 (by rw [hn'def]; linarith)
      set n := cs * n'
      have hnpos : 0 < n := by positivity
      have hpvn : programValue q ε n (.excess i₀) ≤ jh := by
        have := ((hsc n' hn'pos).2.2.1 cs hcs hcs1).2
        have h2 := mul_le_mul_of_nonneg_left hpv'.le hcs.le
        show programValue q ε (cs * n') _ ≤ jh
        linarith
      have hnα : 1 ≤ n * (1 - q i₀) := by
        have hRα : Λ/2 ≤ R * (1 - q i₀) := by
          have h' : Λ/ε * (ε/2) ≤ R * (1 - q i₀) :=
            mul_le_mul hcase.le (by linarith) (by positivity) hRpos.le
          have : Λ/ε * (ε/2) = Λ/2 := by field_simp
          linarith
        have : cs * (Λ/2) / 2 ≤ n * (1 - q i₀) := by
          show cs * (Λ/2)/2 ≤ cs * (R/2) * (1 - q i₀)
          nlinarith
        have h4c : 4 ≤ cs * Λ := by
          have := mul_le_mul_of_nonneg_left hΛc hcs.le
          rwa [mul_div_cancel₀ _ hcs.ne'] at this
        nlinarith
      obtain ⟨π, hπ, hfar, htv⟩ := hhead ι q ε n i₀ hq hε hL h8 h1 hnpos hnα hpvn
      have hb := h10 ι q ε n π hq hε0 hnpos hπ (GlueH.far_one q ε π hπ hfar)
        (by linarith) m hm
      calc min (c1/Λ) (c10*cs/2) * R ≤ (c10*cs/2) * R :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hRpos.le
        _ = c10 * n := by show c10*cs/2*R = c10*(cs*(R/2)); ring
        _ ≤ m := hb
  · -- upper bound
    set n := lam * R
    have hnpos : 0 < n := by positivity
    have hrel : ∀ B : Branch ι, RelevantBranch q i₀ B → StrictBranch q ε B →
        Jfixed ≤ programValue q ε n B := by
      intro B hB hS
      have hB' : B = .excess i₀ ∨ B = .deficit i₀ := by
        unfold RelevantBranch at hB; rwa [if_neg (not_lt.mpr h8)] at hB
      rcases hB' with rfl | rfl
      · have := ((hsc R hRpos).2.2.2 lam hlam1).1
        have h2 := mul_le_mul_of_nonneg_left hFR (by linarith : (0:ℝ) ≤ lam)
        show Jfixed ≤ programValue q ε (lam * R) _
        linarith
      · obtain ⟨p, hp, hpS⟩ := hS
        have hpS' : ε < ∑ i ∈ Finset.univ.erase i₀, max (q i - p i) 0 := hpS
        have hαs : ∑ i ∈ Finset.univ.erase i₀, q i = 1 - q i₀ := by
          rw [← hq.2, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]; ring
        have hle : ∑ i ∈ Finset.univ.erase i₀, max (q i - p i) 0 ≤ 1 - q i₀ := by
          rw [← hαs]; apply Finset.sum_le_sum; intro i _
          exact max_le (by linarith [hp.1 i]) (hq.1 i)
        have hεα : ε < 1 - q i₀ := lt_of_lt_of_le hpS' hle
        have hdne := GlueH.deficit_nonempty q ε i₀ hq hε0 hεα.le
        have hscd := (eq_3_scaling.2.1 ι q ε (.deficit i₀) hq hε hreg' hdne).2.2.2
        have hRα : 1 ≤ R * (1 - q i₀) := by
          have : 1/ε * (1 - q i₀) ≤ R * (1 - q i₀) :=
            mul_le_mul_of_nonneg_right hR1 (by linarith)
          have h2 : 1 ≤ 1/ε * (1 - q i₀) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hε0]; linarith
          linarith
        have hδR : δ ≤ programValue q ε R (.deficit i₀) := by
          by_cases hsm : programValue q ε R (.deficit i₀) ≤ j₀
          · have hcmp := h61 ι q ε R i₀ hq hε hL h8 h1 hRα hdne hsm
            have : 1 ≤ K * programValue q ε R (.deficit i₀) := le_trans hFR hcmp
            have : 1/K ≤ programValue q ε R (.deficit i₀) := by
              rw [div_le_iff₀ hK]; linarith
            exact le_trans (min_le_right _ _) this
          · push Not at hsm; exact le_trans (min_le_left _ _) hsm.le
        have := ((hscd R hRpos).2.2.2 lam hlam1).1
        have h2 := mul_le_mul_of_nonneg_left hδR (by linarith : (0:ℝ) ≤ lam)
        show Jfixed ≤ programValue q ε (lam * R) _
        linarith
    obtain ⟨⟨m, hm, -⟩, hN⟩ := hup ι q ε n i₀ hq hε hL h1 hnpos hrel
    refine ⟨⟨m, hm⟩, ?_⟩
    calc (sampleComplexity q ε : ℝ) ≤ Cu * (n + 1) := hN
      _ ≤ Cu * (lam + 1) * R := by
        show Cu * (lam * R + 1) ≤ Cu * (lam + 1) * R
        nlinarith
