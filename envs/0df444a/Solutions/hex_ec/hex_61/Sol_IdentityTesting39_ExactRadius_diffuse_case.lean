-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.diffuse_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:35:36.25169+00:00
-- url     : https://prove2.me/submissions/661e2f30-40d5-4643-aa38-4f3729d06496

import Theorems.hex_86.hex_ac.Thm_IdentityTesting39_ExactRadius_eq_7_tv_branches
import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments
import Theorems.hex_f3.hex_ca.Thm_IdentityTesting39_ExactRadius_eq_3_scaling
import Theorems.hex_bb.hex_b0.Thm_IdentityTesting39_ExactRadius_eq_4_baseline
import Theorems.hex_66.hex_98.Thm_IdentityTesting39_ExactRadius_sec4_upper_test
import Theorems.hex_84.hex_36.Thm_IdentityTesting39_ExactRadius_sec6_1_comparison
import Theorems.hex_65.hex_d0.Thm_IdentityTesting39_ExactRadius_sec6_head_prior
import Theorems.hex_ae.hex_fd.Thm_IdentityTesting39_ExactRadius_sec10_prior_bound
import Theorems.hex_3c.hex_49.Thm_IdentityTesting39_ExactRadius_sec7_reservoir
import Theorems.hex_90.hex_da.Thm_IdentityTesting39_ExactRadius_sec9_deficit_prior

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

namespace GlueD

lemma one_le_of_ae {α : Type*} [MeasurableSpace α] (π : Measure α) [IsProbabilityMeasure π]
    (T U : Set α) (hT : ∀ᵐ x ∂π, x ∈ T) (hTU : T ⊆ U) : 1 ≤ π U := by
  have h0 : π Uᶜ = 0 := by
    apply measure_mono_null (Set.compl_subset_compl.mpr hTU)
    rw [ae_iff] at hT; simpa [Set.compl_def] using hT
  calc (1 : ℝ≥0∞) = π Set.univ := measure_univ.symm
    _ ≤ π U + π Uᶜ := measure_univ_le_add_compl _
    _ = π U := by rw [h0, add_zero]

end GlueD

set_option maxHeartbeats 2000000 in
theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ → q i₀ < 1/8 →
      (∀ m ∈ admissibleSizes q ε, c*sampleRoot q ε i₀ ≤ (m : ℝ)) ∧
      (admissibleSizes q ε).Nonempty ∧
      (sampleComplexity q ε : ℝ) ≤ C*sampleRoot q ε i₀ := by
  obtain ⟨c1, C1, hc1, hC1, h4⟩ := eq_4_baseline
  obtain ⟨A, Jup, Jfixed, Cu, hA, hJup, hJf, hCu, -, hup⟩ := sec4_upper_test
  obtain ⟨j₀, K, hj₀, hK, h61⟩ := sec6_1_comparison
  obtain ⟨jh, hjh, hhead⟩ := sec6_head_prior
  obtain ⟨j9, hj9, h9⟩ := sec9_deficit_prior
  obtain ⟨c10a, hc10a, h10a⟩ := sec10_prior_bound 1 one_pos le_rfl
  obtain ⟨c10b, hc10b, h10b⟩ := sec10_prior_bound ((1/152 : ℝ)/2) (by norm_num) (by norm_num)
  set cs : ℝ := min 1 (min j9 (min (j₀/256) (jh/(256*K)))) with hcs_def
  have hcs : 0 < cs := lt_min one_pos (lt_min hj9 (lt_min (by positivity) (by positivity)))
  have hcs1 : cs ≤ 1 := min_le_left _ _
  have hcs9 : cs ≤ j9 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hcs0 : cs ≤ j₀/256 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcsh : cs ≤ jh/(256*K) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  set Λ : ℝ := max 2 (4/cs) with hΛ_def
  have hΛ2 : 2 ≤ Λ := le_max_left _ _
  have hΛc : 4/cs ≤ Λ := le_max_right _ _
  have hΛ0 : 0 < Λ := by linarith
  set lam : ℝ := 1 + Jfixed with hlam_def
  have hlam1 : 1 ≤ lam := by linarith
  refine ⟨min (c1/Λ) (min (c10a*cs/2) (c10b*cs/2)), Cu*(lam+1), by positivity, by positivity, ?_⟩
  intro ι _ _ q ε i₀ hq hε hL h8
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := GlueH.eps_lt_one q ε hq hε
  have h1 : q i₀ < 1 := by linarith
  obtain ⟨hleast, hRpos⟩ := eq_3_scaling.2.2 ι q ε i₀ hq hε hL h1
  set R := sampleRoot q ε i₀ with hR_def
  have hfun : ∀ n, functional q ε n i₀ = programValue q ε n .all := fun n => by
    unfold functional; rw [if_pos h8]
  have hR1 : 1/ε ≤ R := hleast.1.1
  have hFR : 1 ≤ programValue q ε R .all := (hfun R) ▸ hleast.1.2
  have hRge1 : 1 ≤ R := le_trans (by rw [le_div_iff₀ hε0]; linarith) hR1
  have hne : (feasibleMoments q ε .all).Nonempty :=
    GlueH.nonempty_of_pos q ε R _ (lt_of_lt_of_le one_pos hFR)
  have hreg : InRegime q .all := fun i => lt_of_le_of_lt (hL i) h8
  have hsc := (eq_3_scaling.2.1 ι q ε .all hq hε hreg hne).2.2.2
  have hnot : ∀ n', 1/ε ≤ n' → n' < R → programValue q ε n' .all < 1 := by
    intro n' h1' h2'
    by_contra hc
    have hmem : n' ∈ rootSet q ε i₀ := ⟨h1', by rw [hfun]; linarith⟩
    exact absurd (hleast.2 hmem) (not_le.mpr h2')
  refine ⟨?_, ?_⟩
  · -- lower bound
    intro m hm
    have hlow := (h4 ι q ε hq hε).1 m hm
    by_cases hcase : R ≤ Λ/ε
    · calc min (c1/Λ) (min (c10a*cs/2) (c10b*cs/2)) * R ≤ (c1/Λ) * R :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hRpos.le
        _ ≤ (c1/Λ) * (Λ/ε) := mul_le_mul_of_nonneg_left hcase (by positivity)
        _ = c1/ε := by field_simp
        _ ≤ m := hlow
    · push Not at hcase
      set n' := R/2 with hn'def
      have hΛε : Λ ≤ Λ/ε := by rw [le_div_iff₀ hε0]; nlinarith
      have hn'1 : 1/ε ≤ n' := by
        have : Λ/ε / 2 ≥ 1/ε := by
          rw [ge_iff_le, div_div, le_div_iff₀ (by positivity)]
          field_simp; linarith
        show 1/ε ≤ R/2; linarith
      have hn'pos : 0 < n' := by positivity
      have hpv' : programValue q ε n' .all < 1 := hnot n' hn'1 (by rw [hn'def]; linarith)
      set n := cs * n' with hn_def
      have hnpos : 0 < n := by positivity
      have hpvn : programValue q ε n .all ≤ cs := by
        have := ((hsc n' hn'pos).2.2.1 cs hcs hcs1).2
        have h2 := mul_le_mul_of_nonneg_left hpv'.le hcs.le
        show programValue q ε (cs * n') _ ≤ cs
        linarith
      have hn2 : 2 ≤ n := by
        have h4c : 4 ≤ cs * Λ := by
          have := mul_le_mul_of_nonneg_left hΛc hcs.le
          rwa [mul_div_cancel₀ _ hcs.ne'] at this
        have : cs * Λ ≤ cs * R := mul_le_mul_of_nonneg_left (by linarith) hcs.le
        show 2 ≤ cs * (R/2); nlinarith
      obtain ⟨x, hx, hxobj⟩ := (hsc n hnpos).1
      have hcost : objective q .all n x ≤ cs := hxobj ▸ hpvn
      by_cases hbig : 1/256 ≤ ε
      · obtain ⟨π, hπ, hfar, htv⟩ := h9 ι q ε n x hq hε hbig (by linarith) hx
          (le_trans hcost hcs9)
        have hb := h10b ι q ε n π hq hε0 hnpos hπ hfar (by linarith) m hm
        calc min (c1/Λ) (min (c10a*cs/2) (c10b*cs/2)) * R ≤ (c10b*cs/2) * R :=
              mul_le_mul_of_nonneg_right
                (le_trans (min_le_right _ _) (min_le_right _ _)) hRpos.le
          _ = c10b * n := by rw [hn_def, hn'def]; ring
          _ ≤ m := hb
      · push Not at hbig
        obtain ⟨S, hS1, hS2, hPV, hLg, h58, ⟨y, hy, hyobj⟩, hpvdef, hmeas, hlift1, hlift2⟩ :=
          sec7_reservoir q ε n cs x hq hε (fun i => lt_of_le_of_lt (hL i) h8) hbig.le hn2 hx
            hcost
        set Q := collapsedReference q S with hQ_def
        have hQn : Q none = ∑ i ∈ S, q i := rfl
        -- strict radius for the collapsed reference
        have hSR : StrictRadius Q ε := by
          have hex : ∃ j, j ∉ S := by
            by_contra hc
            push Not at hc
            have : ∑ i ∈ S, q i = 1 := by
              rw [← hq.2]; congr 1; ext i; simp [hc i]
            linarith
          obtain ⟨j, hj⟩ := hex
          set P : CollapsedLabels S → ℝ := fun l => if l = some ⟨j, hj⟩ then 1 else 0
          have hP : ProbabilityVector P := by
            refine ⟨fun l => by simp only [P]; split_ifs <;> norm_num, ?_⟩
            simp [P]
          refine ⟨hε0, P, hP, ?_⟩
          obtain ⟨htv, -, -⟩ := eq_7_tv_branches P Q none hP hPV
          rw [htv]
          have hsingle : max (P (some ⟨j, hj⟩) - Q (some ⟨j, hj⟩)) 0 ≤
              ∑ l ∈ Finset.univ.erase none, max (P l - Q l) 0 :=
            Finset.single_le_sum (f := fun l => max (P l - Q l) 0)
              (fun l _ => le_max_right _ _) (by simp)
          have hqj : q j < 1/8 := lt_of_le_of_lt (hL j) h8
          have hval : P (some ⟨j, hj⟩) - Q (some ⟨j, hj⟩) = 1 - q j := by
            simp [P, Q, collapsedReference]
          rw [hval] at hsingle
          have hb : ε < 1/256 := hbig
          calc ε < 1 - q j := by linarith
            _ ≤ max (1 - q j) 0 := le_max_left _ _
            _ ≤ _ := hsingle
            _ ≤ _ := le_max_right _ _
        have hQ8 : 1/8 ≤ Q none := by rw [hQn]; linarith
        have hQ1 : Q none < 1 := by rw [hQn]; linarith
        have hnα : 1 ≤ n * (1 - Q none) := by nlinarith
        have hdef_small : programValue Q ε n (.deficit none) ≤ j₀ := by
          have : 256 * cs ≤ j₀ := by
            have := mul_le_mul_of_nonneg_left hcs0 (by norm_num : (0:ℝ) ≤ 256)
            linarith [show (256:ℝ) * (j₀/256) = j₀ by ring]
          linarith
        have hcmp := h61 _ Q ε n none hPV hSR hLg hQ8 hQ1 hnα ⟨y, hy⟩ hdef_small
        have hexc_small : programValue Q ε n (.excess none) ≤ jh := by
          have h256 : 256 * K * cs ≤ jh := by
            have := mul_le_mul_of_nonneg_left hcsh (by positivity : (0:ℝ) ≤ 256*K)
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          have := mul_le_mul_of_nonneg_left hpvdef hK.le
          nlinarith
        obtain ⟨π, hπ, hfar, htv⟩ :=
          hhead _ Q ε n none hPV hSR hLg hQ8 hQ1 hnpos hnα hexc_small
        obtain ⟨hπL, htvL⟩ := hlift2 π hπ
        have hfarL : ENNReal.ofReal 1 ≤ farMass q ε (liftPrior q S π) := by
          rw [ENNReal.ofReal_one]
          have := hπ.1
          unfold farMass liftPrior
          refine le_trans ?_ (Measure.le_map_apply hmeas.aemeasurable _)
          apply GlueD.one_le_of_ae π
            {P | ProbabilityVector P ∧
              ε < FoundationsRL.GeneralDM.totalVariationDiscrete P Q}
          · filter_upwards [hπ.2, hfar] with P h1 h2 using ⟨h1, h2⟩
          · rintro P ⟨h1, h2⟩
            show ε < FoundationsRL.GeneralDM.totalVariationDiscrete (liftVector q S P) q
            rw [(hlift1 P h1).2]; exact h2
        have hb := h10a ι q ε n (liftPrior q S π) hq hε0 hnpos hπL hfarL
          (by linarith) m hm
        calc min (c1/Λ) (min (c10a*cs/2) (c10b*cs/2)) * R ≤ (c10a*cs/2) * R :=
              mul_le_mul_of_nonneg_right
                (le_trans (min_le_right _ _) (min_le_left _ _)) hRpos.le
          _ = c10a * n := by rw [hn_def, hn'def]; ring
          _ ≤ m := hb
  · -- upper bound
    set n := lam * R
    have hnpos : 0 < n := by positivity
    have hrel : ∀ B : Branch ι, RelevantBranch q i₀ B → StrictBranch q ε B →
        Jfixed ≤ programValue q ε n B := by
      intro B hB _
      have hB' : B = .all := by unfold RelevantBranch at hB; rwa [if_pos h8] at hB
      subst hB'
      have := ((hsc R hRpos).2.2.2 lam hlam1).1
      have h2 := mul_le_mul_of_nonneg_left hFR (by linarith : (0:ℝ) ≤ lam)
      show Jfixed ≤ programValue q ε (lam * R) _
      linarith
    obtain ⟨⟨m, hm, -⟩, hN⟩ := hup ι q ε n i₀ hq hε hL h1 hnpos hrel
    refine ⟨⟨m, hm⟩, ?_⟩
    calc (sampleComplexity q ε : ℝ) ≤ Cu * (n + 1) := hN
      _ ≤ Cu * (lam + 1) * R := by
        show Cu * (lam * R + 1) ≤ Cu * (lam + 1) * R
        nlinarith
