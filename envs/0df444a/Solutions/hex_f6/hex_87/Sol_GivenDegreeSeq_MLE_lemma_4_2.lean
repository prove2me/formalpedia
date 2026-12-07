-- Prove2me | solution 1 for GivenDegreeSeq.MLE.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T03:48:25.859125+00:00
-- url     : https://prove2.me/submissions/e458b78b-70a9-4c7c-838b-94e84ba438fc

import Mathlib
import Definitions.hex_6a.hex_d9.Def_GivenDegreeSeq_MLE_BetaModel
open scoped BigOperators
open GivenDegreeSeq.MLE
namespace DegreeLikelihood

/-- Lemma 4.2's deterministic comparison: uniform degree error ε
costs at most n ε of slack, simultaneously for every test set. -/
theorem slack_lower_of_uniform_error {n : ℕ} (e d : Fin n → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ i, |d i - e i| ≤ ε) (B : Finset (Fin n)) :
    slack e B - (n : ℝ) * ε ≤ slack d B := by
  have hmin (i : Fin n) : min (e i) (B.card : ℝ) - ε ≤ min (d i) (B.card : ℝ) := by
    refine le_min ?_ ?_
    · linarith [(abs_le.mp (h i)).1, min_le_left (e i) (B.card : ℝ)]
    · linarith [min_le_right (e i) (B.card : ℝ)]
  have hs : (∑ i ∈ Bᶜ, (min (e i) (B.card : ℝ) - ε)) ≤
      ∑ i ∈ Bᶜ, min (d i) (B.card : ℝ) :=
    Finset.sum_le_sum (fun i _ => hmin i)
  have ht : (∑ i ∈ B, d i) ≤ ∑ i ∈ B, (e i + ε) :=
    Finset.sum_le_sum (fun i _ => by linarith [(abs_le.mp (h i)).2])
  rw [Finset.sum_sub_distrib] at hs
  rw [Finset.sum_add_distrib] at ht
  have hc := Finset.sum_add_sum_compl B (fun _ : Fin n => ε)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hs ht hc
  unfold slack
  linarith only [hs, ht, hc]

#print axioms slack_lower_of_uniform_error
end DegreeLikelihood
open scoped BigOperators
open GivenDegreeSeq.MLE
namespace DegreeLikelihood

/-- A symmetric edge-probability array with zero diagonal has expected
Erdős–Gallai slack at least the missing mass on its induced pairs. -/
theorem expected_slack_of_pair_bound {n : ℕ} (p : Fin n → Fin n → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hs : ∀ i j, p i j = p j i) (hd : ∀ i, p i i = 0)
    (hp₀ : ∀ i j, 0 ≤ p i j) (hp₁ : ∀ i j, i ≠ j → p i j ≤ 1 - δ)
    (B : Finset (Fin n)) :
    δ * (B.card : ℝ) * ((B.card : ℝ) - 1) ≤
      slack (fun i => ∑ j, p i j) B := by
  classical
  have hb (j : Fin n) (hj : j ∈ Bᶜ) :
      (∑ i ∈ B, p j i) ≤ min (∑ i, p j i) (B.card : ℝ) := by
    refine le_min (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      fun i _ _ => hp₀ j i) ?_
    have hrow : (∑ i ∈ B, p j i) ≤ ∑ _i ∈ B, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hp₁ j i (fun he => (Finset.mem_compl.mp hj) (he.symm ▸ hi))).trans
        (sub_le_self 1 hδ)
    simpa using hrow
  have hcross := Finset.sum_le_sum (s := Bᶜ) (fun j hj => hb j hj)
  have heq : (∑ i ∈ B, ∑ j, p i j) =
      (∑ i ∈ B, ∑ j ∈ B, p i j) + ∑ j ∈ Bᶜ, ∑ i ∈ B, p j i := by
    calc
      _ = ∑ i ∈ B, ((∑ j ∈ B, p i j) + ∑ j ∈ Bᶜ, p i j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_add_sum_compl B (p i)).symm
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm (f := p)]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact hs i j
  have hp (i : Fin n) (hi : i ∈ B) :
      (∑ j ∈ B, p i j) ≤ ((B.card : ℝ) - 1) * (1 - δ) := by
    have hc : ((B.erase i).card : ℝ) = (B.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),
        Nat.cast_one]
    have hz := Finset.sum_erase_add B (p i) hi
    rw [hd i, add_zero] at hz
    rw [← hz, ← hc]
    have h := Finset.sum_le_sum (s := B.erase i) (fun j hj =>
      hp₁ i j (Finset.mem_erase.mp hj).1.symm)
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  have hinside := Finset.sum_le_sum (s := B) (fun i hi => hp i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at hinside
  unfold slack
  nlinarith only [hcross, heq, hinside]

#print axioms expected_slack_of_pair_bound
end DegreeLikelihood

open GivenDegreeSeq.FixedPoint
namespace DegreeLikelihood

noncomputable def lowerProb (L : ℝ) : ℝ := Real.exp (-2*L) / (1 + Real.exp (-2*L))

theorem lowerProb_pos (L : ℝ) : 0 < lowerProb L := by
  unfold lowerProb
  positivity

theorem lowerProb_lt_one (L : ℝ) : lowerProb L < 1 := by
  unfold lowerProb
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem edgeProb_bounds {n : ℕ} (β : Fin n → ℝ) (L : ℝ) (hβ : ∀ i, |β i| ≤ L)
    (i j : Fin n) : lowerProb L ≤ edgeProb β i j ∧ edgeProb β i j ≤ 1 - lowerProb L := by
  have monotone : Monotone (fun x : ℝ => Real.exp x / (1+Real.exp x)) := by
    intro x y hxy
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [Real.exp_le_exp.mpr hxy]
  have hsumlo : -2*L ≤ β i + β j := by linarith [(abs_le.mp (hβ i)).1,(abs_le.mp (hβ j)).1]
  have hsumhi : β i + β j ≤ 2*L := by linarith [(abs_le.mp (hβ i)).2,(abs_le.mp (hβ j)).2]
  refine ⟨monotone hsumlo, (monotone hsumhi).trans ?_⟩
  change Real.exp (2*L)/(1+Real.exp (2*L)) ≤ 1 - lowerProb L
  suffices hh : Real.exp (2*L)/(1+Real.exp (2*L)) = 1-lowerProb L by rw [hh]
  unfold lowerProb
  rw [show -2*L = -(2*L) by ring, Real.exp_neg]
  have hp := Real.exp_pos (2*L)
  have h₁ : 1 + Real.exp (2*L) ≠ 0 := by positivity
  have h₂ : 1 + (Real.exp (2*L))⁻¹ ≠ 0 := by positivity
  field_simp [hp.ne', h₁, h₂] <;> ring

/-- The diagonal-zero array has row sums exactly the posted dbar. -/
theorem dbar_as_zero_diagonal_sum {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    dbar β i = ∑ j, if i = j then 0 else edgeProb β i j := by
  classical
  let f (j : Fin n) : ℝ := if i=j then 0 else edgeProb β i j
  have he := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hz : f i = 0 := by simp [f]
  rw [hz, add_zero] at he
  change dbar β i = ∑ j, f j
  rw [← he, dbar]
  apply Finset.sum_congr rfl
  intro j hj
  simp [f, (Finset.mem_erase.mp hj).1.symm]

theorem expected_beta_slack {n : ℕ} (β : Fin n → ℝ) (L : ℝ)
    (hβ : ∀ i, |β i| ≤ L) (B : Finset (Fin n)) :
    lowerProb L * (B.card : ℝ) * ((B.card : ℝ) - 1) ≤ slack (dbar β) B := by
  classical
  let p (i j : Fin n) : ℝ := if i=j then 0 else edgeProb β i j
  have hrow : (fun i => ∑ j, p i j) = dbar β := by
    funext i
    exact (dbar_as_zero_diagonal_sum β i).symm
  rw [← hrow]
  apply expected_slack_of_pair_bound p (lowerProb L) (lowerProb_pos L).le
  · intro i j
    by_cases h : i=j
    · simp [p,h]
    · simp [p,h,Ne.symm h,edgeProb,add_comm]
  · intro i
    simp [p]
  · intro i j
    by_cases hij : i=j
    · simp [p,hij]
    · simpa [p,hij] using (lowerProb_pos L).le.trans (edgeProb_bounds β L hβ i j).1
  · intro i j hij
    simpa [p,hij] using (edgeProb_bounds β L hβ i j).2

#print axioms edgeProb_bounds
#print axioms dbar_as_zero_diagonal_sum
#print axioms expected_beta_slack
end DegreeLikelihood

namespace DegreeLikelihood

/-- Keep the source's constants uniform in c: half the high-probability
error budget absorbs the missing one per inside vertex. -/
theorem finite_pair_loss (n b c δ x : ℝ)
    (hn : 0 ≤ n) (hb : 0 ≤ b) (hbn : b ≤ n) (hc : 0 ≤ c)
    (hcb : c*n ≤ b) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hx : 2 ≤ x) :
    (δ * c^2) * n^2 - n*x ≤ δ*b*(b-1) - n*(x/2) := by
  have hsq : (c*n)^2 ≤ b^2 := pow_le_pow_left₀ (mul_nonneg hc hn) hcb 2
  have hsq' := mul_le_mul_of_nonneg_left hsq hδ
  have hdb := mul_le_mul_of_nonneg_right hδ1 hb
  have hx' := mul_le_mul_of_nonneg_left (show 1 ≤ x/2 by linarith) hn
  nlinarith only [hsq',hdb,hbn,hx']

theorem two_le_degree_radius {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ Real.sqrt (6 * (n : ℝ) * Real.log (n : ℝ)) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : (1/2 : ℝ) ≤ Real.log (n : ℝ) :=
    (show (1/2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) hn')
  have hp := mul_le_mul hn' hl (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith : 0 ≤ (n : ℝ))
  have hs : (2 : ℝ)^2 ≤ 6 * (n : ℝ) * Real.log (n : ℝ) := by nlinarith only [hp]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt hs

theorem observed_beta_slack {n : ℕ} (hn : 2 ≤ n) (β : Fin n → ℝ)
    (L c : ℝ) (hc : 0 ≤ c) (hβ : ∀ i, |β i| ≤ L)
    (d : Fin n → ℝ)
    (herr : ∀ i, |d i - dbar β i| ≤ Real.sqrt (6 * (n : ℝ) * Real.log n)/2)
    (B : Finset (Fin n)) (hB : c * (n : ℝ) ≤ (B.card : ℝ)) :
    (lowerProb L * c^2) * (n : ℝ)^2 -
        (n : ℝ) * Real.sqrt (6 * (n : ℝ) * Real.log n) ≤ slack d B := by
  have hcard : (B.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show B.card ≤ n by simpa using Finset.card_le_univ B)
  have h1 := finite_pair_loss (n : ℝ) (B.card : ℝ) c (lowerProb L)
    (Real.sqrt (6 * (n : ℝ) * Real.log n)) (by positivity) (by positivity) hcard hc hB
    (lowerProb_pos L).le (lowerProb_lt_one L).le (two_le_degree_radius hn)
  have h2 := expected_beta_slack β L hβ B
  have h3 := slack_lower_of_uniform_error (dbar β) d _ (by positivity) herr B
  linarith only [h1,h2,h3]

#print axioms finite_pair_loss
#print axioms observed_beta_slack
end DegreeLikelihood

open Filter MeasureTheory

namespace DegreeLikelihood

theorem degree_radius_eventually_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ n : ℕ, C < (n : ℝ) →
      Real.sqrt (6 * (n : ℝ) * Real.log (n : ℝ)) ≤ δ * ((n : ℝ)-1) := by
  have heps : 0 < δ^2/24 := by positivity
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound heps)
  refine ⟨max 2 A, le_max_left _ _, ?_⟩
  intro n hn
  have hn₂ : (2 : ℝ) ≤ n := (le_max_left 2 A).trans hn.le
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  have hlog := hA (n : ℝ) ((le_max_right 2 A).trans hn.le)
  change |Real.log (n : ℝ)| ≤ δ^2/24 * |(n : ℝ)| at hlog
  rw [abs_of_nonneg hn₀] at hlog
  have hlu := (le_abs_self _).trans hlog
  have hsc := mul_le_mul_of_nonneg_left hlu (show 0 ≤ 6*(n : ℝ) by positivity)
  have hs : 6*(n : ℝ)*Real.log (n : ℝ) ≤ (δ*(n : ℝ)/2)^2 := by nlinarith only [hsc]
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (show 0 ≤ δ*(n : ℝ)/2 by positivity)] at hr
  have hz := mul_le_mul_of_nonneg_left
    (show (n : ℝ)/2 ≤ (n : ℝ)-1 by linarith) hδ.le
  linarith only [hr,hz]

theorem dbar_degree_margins {n : ℕ} (β : Fin n → ℝ) (L : ℝ)
    (hβ : ∀ i, |β i| ≤ L) (i : Fin n) :
    lowerProb L * ((n : ℝ)-1) ≤ dbar β i ∧ dbar β i ≤ (1-lowerProb L)*((n : ℝ)-1) := by
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by have := i.isLt; omega), Nat.cast_one]
  have hleft := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j _ => (edgeProb_bounds β L hβ i j).1)
  have hright := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j _ => (edgeProb_bounds β L hβ i j).2)
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hleft hright
  unfold dbar
  exact ⟨by linarith only [hleft], by linarith only [hright]⟩

/-- All of Lemma 4.2 except the uniform concentration estimate for its
explicit finite measure. The assumption is the sole probabilistic input. -/
theorem lemma_4_2_from_uniform_concentration
    (conc : ∀ n : ℕ, 2 ≤ n → ∀ β : Fin n → ℝ,
      ENNReal.ofReal (1 - 2 / (n : ℝ)^2) ≤
        betaModel β {G | ∀ i, |deg G i - dbar β i| ≤
          Real.sqrt (6 * (n : ℝ) * Real.log n)/2}) :
    ∀ L : ℝ, 0 ≤ L → ∃ C c₁ c₂ : ℝ, 0 < C ∧ c₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ c₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c₃ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ n : ℕ, C < (n : ℝ) → ∀ β : Fin n → ℝ, (∀ i, |β i| ≤ L) →
          ENNReal.ofReal (1 - 2 / (n : ℝ) ^ 2) ≤
            betaModel β {G | (∀ i, c₂ * ((n : ℝ) - 1) ≤ deg G i ∧ deg G i ≤ c₁ * ((n : ℝ) - 1)) ∧
              ∀ B : Finset (Fin n), c * (n : ℝ) ≤ (B.card : ℝ) →
                (c₃ - Real.sqrt (6 * Real.log n / n)) * (n : ℝ) ^ 2 ≤ slack (deg G) B} := by
  intro L hL
  let δ := lowerProb L
  have hδ₀ : 0 < δ := lowerProb_pos L
  have hδ₁ : δ < 1 := lowerProb_lt_one L
  obtain ⟨C,hC,hsmall⟩ := degree_radius_eventually_small hδ₀
  refine ⟨C,1-δ/2,δ/2,by linarith,⟨by linarith,by linarith⟩,⟨by positivity,by linarith⟩,?_⟩
  intro c hc
  have hc₂ : c^2 < 1 := by nlinarith only [hc.1,hc.2]
  refine ⟨δ*c^2,⟨mul_pos hδ₀ (pow_pos hc.1 _),(mul_lt_mul_of_pos_left hc₂ hδ₀).trans (by simpa using hδ₁)⟩,?_⟩
  intro n hn β hβ
  have hn₂ : (2 : ℝ) ≤ n := hC.trans hn.le
  have hn₂' : 2 ≤ n := by exact_mod_cast hn₂
  have hn₀ : (0 : ℝ) < n := by linarith
  have hsmall' := hsmall n hn
  apply (conc n hn₂' β).trans
  apply measure_mono
  intro G hG
  change (∀ i, |deg G i - dbar β i| ≤ Real.sqrt (6*(n : ℝ)*Real.log n)/2) at hG
  refine ⟨?_,?_⟩
  · intro i
    have hmean := dbar_degree_margins β L hβ i
    change δ*((n : ℝ)-1) ≤ dbar β i ∧ dbar β i ≤ (1-δ)*((n : ℝ)-1) at hmean
    have herr := abs_le.mp (hG i)
    constructor <;> nlinarith only [hmean.1,hmean.2,herr.1,herr.2,hsmall']
  · intro B hB
    have H := observed_beta_slack hn₂' β L c hc.1.le hβ (deg G) hG B hB
    have hfactor : Real.sqrt (6 * (n : ℝ) * Real.log n) =
        (n : ℝ) * Real.sqrt (6 * Real.log n / n) := by
      have he : 6*(n : ℝ)*Real.log n = (n : ℝ)^2*(6*Real.log n/n) := by
        field_simp [hn₀.ne']
        <;> ring
      rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn₀.le]
    rw [hfactor] at H
    change (δ*c^2 - Real.sqrt (6*Real.log n/n))*(n : ℝ)^2 ≤ slack (deg G) B
    change δ*c^2*(n : ℝ)^2 - (n : ℝ)*((n : ℝ)*Real.sqrt (6*Real.log n/n)) ≤ slack (deg G) B at H
    nlinarith only [H]

#print axioms degree_radius_eventually_small
#print axioms dbar_degree_margins
#print axioms lemma_4_2_from_uniform_concentration

end DegreeLikelihood

open scoped Topology
namespace DegreeLikelihood

/-- Bounded local preimages turn a point of the closure into an actual image.
Only compactness and continuity are needed for this part of the proof. -/
theorem mem_image_of_local_compact_preimages {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    {d : Y} (hd : d ∈ closure (Set.range f)) {U : Set Y} (hU : U ∈ 𝓝 d)
    (hpre : Set.range f ∩ U ⊆ f '' K) : d ∈ f '' K := by
  have hd' : d ∈ closure (Set.range f ∩ U) := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨y,hy⟩ := mem_closure_iff_nhds.mp hd (V ∩ U) (Filter.inter_mem hV hU)
    exact ⟨y,hy.1.1,hy.2,hy.1.2⟩
  exact closure_minimal hpre (hK.image hf).isClosed hd'

theorem continuous_dbar (n : ℕ) :
    Continuous (fun β : Fin n → ℝ => dbar β) := by
  apply continuous_pi
  intro i
  simp only [dbar]
  apply continuous_finset_sum
  intro j _
  unfold edgeProb
  have he : Continuous (fun β : Fin n → ℝ => Real.exp (β i + β j)) :=
    Real.continuous_exp.comp ((continuous_apply i).add (continuous_apply j))
  exact he.div (continuous_const.add he) (fun β => by positivity)

theorem recover_MLEq_of_local_bounded_dbar {n : ℕ} (d : Fin n → ℝ) (M : ℝ)
    (hd : d ∈ closure (Set.range (fun β : Fin n → ℝ => dbar β)))
    {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 d)
    (hpre : ∀ y ∈ Set.range (fun β : Fin n → ℝ => dbar β) ∩ U,
      ∃ β : Fin n → ℝ, ‖β‖ ≤ M ∧ dbar β = y) :
    ∃ β : Fin n → ℝ, MLEq d β ∧ ‖β‖ ≤ M := by
  have hsub : Set.range (fun β : Fin n → ℝ => dbar β) ∩ U ⊆
      (fun β : Fin n → ℝ => dbar β) '' Metric.closedBall 0 M := by
    intro y hy
    obtain ⟨β,hβ,heq⟩ := hpre y hy
    exact ⟨β, Metric.mem_closedBall.mpr (by simpa using hβ),heq⟩
  obtain ⟨β,hβ,heq⟩ := mem_image_of_local_compact_preimages
    (continuous_dbar n) (isCompact_closedBall (0 : Fin n → ℝ) M) hd hU hsub
  refine ⟨β,?_ ,?_⟩
  · intro i
    exact (congrFun heq i).symm
  · simpa using Metric.mem_closedBall.mp hβ

#print axioms mem_image_of_local_compact_preimages
#print axioms recover_MLEq_of_local_bounded_dbar
end DegreeLikelihood
namespace GivenDegreeSeq.MLE
open MeasureTheory
open scoped BigOperators NNReal
open Classical
noncomputable section

private theorem edge_nonneg {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    0 ≤ FixedPoint.edgeProb β i j := by
  unfold FixedPoint.edgeProb
  positivity

private theorem edge_le_one {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    FixedPoint.edgeProb β i j ≤ 1 := by
  unfold FixedPoint.edgeProb
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem weight_nonneg {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    0 ≤ graphWeight β G := by
  unfold graphWeight
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact edge_nonneg β i j
  · exact sub_nonneg.mpr (edge_le_one β i j)

private theorem edge_symm {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    FixedPoint.edgeProb β i j = FixedPoint.edgeProb β j i := by
  simp [FixedPoint.edgeProb, add_comm]

-- Use one Boolean coordinate for each strictly ordered vertex pair.
abbrev EdgeIndex (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def bits {n : ℕ} (G : SimpleGraph (Fin n)) : EdgeIndex n → Bool :=
  fun e => decide (G.Adj e.1.1 e.1.2)

def fromBits {n : ℕ} (x : EdgeIndex n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => ∃ h : i < j, x ⟨(i,j),h⟩ = true)

theorem bits_fromBits {n : ℕ} (x : EdgeIndex n → Bool) :
    bits (fromBits x) = x := by
  funext e
  obtain ⟨⟨i,j⟩,h⟩ := e
  simp [bits, fromBits, SimpleGraph.fromRel, h, not_lt_of_ge h.le, h.ne]

theorem fromBits_bits {n : ℕ} (G : SimpleGraph (Fin n)) :
    fromBits (bits G) = G := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [fromBits, bits, SimpleGraph.fromRel, h, not_lt_of_ge h.le, h.ne]
  · simp [fromBits, SimpleGraph.fromRel]
  · simp [fromBits, bits, SimpleGraph.fromRel, h, not_lt_of_ge h.le, h.ne', G.adj_comm i j]

def bitsEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (EdgeIndex n → Bool) :=
  ⟨bits, fromBits, fromBits_bits, bits_fromBits⟩

instance graphMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun G => by
    have h : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.Adj ⁻¹' ({G.Adj} : Set (Fin n → Fin n → Prop)) := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => congrArg SimpleGraph.Adj h, fun h => SimpleGraph.ext h⟩
    rw [h]
    exact SimpleGraph.measurable_adj (measurableSet_singleton _)⟩

open ProbabilityTheory

def edgeParam {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) : unitInterval :=
  ⟨FixedPoint.edgeProb β e.1.1 e.1.2, edge_nonneg β _ _, edge_le_one β _ _⟩

def edgeLaw {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) : Measure Bool :=
  bernoulliMeasure true false (edgeParam β e)

instance edgeLaw_probability {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) :
    IsProbabilityMeasure (edgeLaw β e) := by
  unfold edgeLaw
  infer_instance

theorem graphWeight_product {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    graphWeight β G = ∏ e : EdgeIndex n,
      (if G.Adj e.1.1 e.1.2 then FixedPoint.edgeProb β e.1.1 e.1.2
        else 1 - FixedPoint.edgeProb β e.1.1 e.1.2) := by
  unfold graphWeight
  let f : Fin n × Fin n → ℝ := fun e =>
    if G.Adj e.1 e.2 then FixedPoint.edgeProb β e.1 e.2 else 1 - FixedPoint.edgeProb β e.1 e.2
  change (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), f (i,j)) =
    ∏ e : EdgeIndex n, f e.val
  rw [← Finset.prod_subtype (p := fun e : Fin n × Fin n => e.1 < e.2)
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)) (by simp) f]
  simp only [Finset.prod_filter, Fintype.prod_prod_type]

theorem betaModel_singleton {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    betaModel β {G} = ENNReal.ofReal (graphWeight β G) := by
  unfold betaModel
  rw [Measure.finsetSum_apply _ _ {G}]
  simp [Measure.smul_apply, Measure.dirac_apply', Pi.single_apply, eq_comm]

theorem edgeLaw_singleton {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) (b : Bool) :
    edgeLaw β e {b} =
      ENNReal.ofReal (if b then FixedPoint.edgeProb β e.1.1 e.1.2
        else 1 - FixedPoint.edgeProb β e.1.1 e.1.2) := by
  cases b <;> simp [edgeLaw, edgeParam, unitInterval.toNNReal,
    unitInterval.symm, ENNReal.ofReal, Real.toNNReal_of_nonneg (edge_nonneg β _ _),
    Real.toNNReal_of_nonneg (sub_nonneg.mpr (edge_le_one β _ _))] <;> rfl

theorem betaModel_map_bits {n : ℕ} (β : Fin n → ℝ) :
    (betaModel β).map bits = Measure.pi (edgeLaw β) := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_countable bits) (measurableSet_singleton x),
    Measure.pi_singleton]
  have h : bits ⁻¹' ({x} : Set (EdgeIndex n → Bool)) = {fromBits x} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro he
      rw [← fromBits_bits G, he]
    · rintro rfl
      exact bits_fromBits x
  rw [h, betaModel_singleton, graphWeight_product]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro e _
    rw [edgeLaw_singleton]
    have hb := congrFun (bits_fromBits x) e
    simp only [bits] at hb
    rw [← hb]
    simp
  · intro e _
    split_ifs
    · exact edge_nonneg β _ _
    · exact sub_nonneg.mpr (edge_le_one β _ _)

instance betaModel_probability {n : ℕ} (β : Fin n → ℝ) :
    IsProbabilityMeasure (betaModel β) := by
  constructor
  have h := congrArg (fun μ : Measure (EdgeIndex n → Bool) => μ Set.univ) (betaModel_map_bits β)
  rw [Measure.map_apply (measurable_of_countable bits) MeasurableSet.univ,
    Set.preimage_univ] at h
  exact h.trans (measure_univ (μ := Measure.pi (edgeLaw β)))

theorem betaModel_edge_marginal {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) :
    (betaModel β).map (fun G => bits G e) = edgeLaw β e := by
  have h := congrArg (Measure.map (Function.eval e)) (betaModel_map_bits β)
  rw [Measure.map_map (measurable_pi_apply e) (measurable_of_countable bits)] at h
  exact h.trans (measurePreserving_eval (edgeLaw β) e).map_eq

theorem betaModel_edges_independent {n : ℕ} (β : Fin n → ℝ) :
    iIndepFun (fun (e : EdgeIndex n) G => bits G e) (betaModel β) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun e => (measurable_of_countable (fun G : SimpleGraph (Fin n) => bits G e)).aemeasurable)).2
  change (betaModel β).map bits = Measure.pi (fun e => (betaModel β).map (fun G => bits G e))
  simp_rw [betaModel_edge_marginal]
  exact betaModel_map_bits β

abbrev StarIndex {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

def starEdge {n : ℕ} (i : Fin n) (j : StarIndex i) : EdgeIndex n :=
  if h : i < j.val then ⟨(i,j.val),h⟩
  else ⟨(j.val,i), lt_of_le_of_ne (le_of_not_gt h) j.property⟩

theorem starEdge_injective {n : ℕ} (i : Fin n) : Function.Injective (starEdge i) := by
  intro j k h
  apply Subtype.ext
  have h1 := congrArg (fun e : EdgeIndex n => e.val.1) h
  have h2 := congrArg (fun e : EdgeIndex n => e.val.2) h
  by_cases hj : i < j.val <;> by_cases hk : i < k.val <;>
    simp [starEdge, hj, hk] at h1 h2
  all_goals aesop

theorem starEdge_bits {n : ℕ} (i : Fin n) (j : StarIndex i) (G : SimpleGraph (Fin n)) :
    bits G (starEdge i j) = decide (G.Adj i j.val) := by
  by_cases h : i < j.val
  · simp [starEdge, bits, h]
  · simp [starEdge, bits, h, G.adj_comm i j.val]

theorem star_edges_independent {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    iIndepFun (fun (j : StarIndex i) (G : SimpleGraph (Fin n)) => decide (G.Adj i j.val))
      (betaModel β) := by
  have h := (betaModel_edges_independent β).precomp (starEdge_injective i)
  simpa only [starEdge_bits] using h

def boolReal (b : Bool) : ℝ := if b then 1 else 0

def starIndicator {n : ℕ} (i : Fin n) (j : StarIndex i) (G : SimpleGraph (Fin n)) : ℝ :=
  boolReal (decide (G.Adj i j.val))

theorem starIndicator_mean {n : ℕ} (β : Fin n → ℝ) (i : Fin n) (j : StarIndex i) :
    (∫ G, starIndicator i j G ∂ betaModel β) = FixedPoint.edgeProb β i j.val := by
  have hm : (betaModel β).map (fun G => decide (G.Adj i j.val)) = edgeLaw β (starEdge i j) := by
    simpa only [starEdge_bits] using betaModel_edge_marginal β (starEdge i j)
  calc
    _ = ∫ b, boolReal b ∂ (betaModel β).map (fun G => decide (G.Adj i j.val)) := by
      exact (integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable boolReal).aestronglyMeasurable).symm
    _ = FixedPoint.edgeProb β i j.val := by
      rw [hm, edgeLaw, integral_bernoulliMeasure]
      simp [boolReal]
      by_cases h : i < j.val
      · simp [edgeParam, starEdge, h]
      · simp [edgeParam, starEdge, h, edge_symm β j.val i]

theorem degree_star_sum {n : ℕ} (i : Fin n) (G : SimpleGraph (Fin n)) :
    deg G i = ∑ j : StarIndex i, starIndicator i j G := by
  unfold deg
  rw [SimpleGraph.degree_eq_sum_if_adj]
  calc
    _ = ∑ j ∈ Finset.univ.erase i, if G.Adj i j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_erase_add _ (fun j => if G.Adj i j then (1 : ℝ) else 0)
        (Finset.mem_univ i)]
      simp
    _ = ∑ j : StarIndex i, (if G.Adj i j.val then (1 : ℝ) else 0) :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by simp [starIndicator, boolReal]

theorem dbar_star_sum {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    dbar β i = ∑ j : StarIndex i, FixedPoint.edgeProb β i j.val := by
  unfold dbar
  exact Finset.sum_subtype (Finset.univ.erase i) (by simp) (FixedPoint.edgeProb β i)

theorem star_centered_independent {n : ℕ} (β : Fin n → ℝ) (i : Fin n) (sign : ℝ) :
    iIndepFun (fun (j : StarIndex i) G =>
      sign * (starIndicator i j G - FixedPoint.edgeProb β i j.val)) (betaModel β) := by
  exact (star_edges_independent β i).comp
    (fun j b => sign * (boolReal b - FixedPoint.edgeProb β i j.val))
    (fun _ => measurable_of_countable _)

theorem star_centered_subgaussian {n : ℕ} (β : Fin n → ℝ) (i : Fin n) (j : StarIndex i) :
    HasSubgaussianMGF (fun G => starIndicator i j G - FixedPoint.edgeProb β i j.val)
      (1/4 : ℝ≥0) (betaModel β) := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := betaModel β)
    (X := starIndicator i j) (a := 0) (b := 1)
    (measurable_of_countable _).aemeasurable (ae_of_all _ fun G => by
      unfold starIndicator boolReal
      split_ifs <;> norm_num)
  rw [starIndicator_mean] at h
  convert h using 1; norm_num

theorem star_card {n : ℕ} (i : Fin n) : Fintype.card (StarIndex i) = n - 1 := by
  change Fintype.card {j : Fin n // ¬ j = i} = n - 1
  rw [Fintype.card_subtype_compl]
  simp

theorem degree_tail_signed {n : ℕ} (β : Fin n → ℝ) (i : Fin n)
    (t : ℝ) (ht : 0 ≤ t) (sign : ℝ) (hs : sign = 1 ∨ sign = -1) :
    (betaModel β).real {G | t ≤ sign * (deg G i - dbar β i)}
      ≤ Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) := by
  have hb : ∀ j ∈ (Finset.univ : Finset (StarIndex i)),
      HasSubgaussianMGF (fun G => sign * (starIndicator i j G - FixedPoint.edgeProb β i j.val))
        (1/4 : ℝ≥0) (betaModel β) := by
    intro j _
    rcases hs with rfl | rfl
    · simpa using star_centered_subgaussian β i j
    · have hneg := (star_centered_subgaussian β i j).neg
      change HasSubgaussianMGF
        (fun G => -(starIndicator i j G - FixedPoint.edgeProb β i j.val))
        (1/4 : ℝ≥0) (betaModel β) at hneg
      simpa only [neg_one_mul] using hneg
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (star_centered_independent β i sign) hb ht
  have he : {G | t ≤ ∑ j : StarIndex i,
      sign * (starIndicator i j G - FixedPoint.edgeProb β i j.val)} =
      {G | t ≤ sign * (deg G i - dbar β i)} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← degree_star_sum, ← dbar_star_sum]
  rw [he] at h
  convert h using 2
  push_cast
  simp
  ring

theorem degree_abs_tail {n : ℕ} (β : Fin n → ℝ) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    (betaModel β).real {G | t ≤ |deg G i - dbar β i|}
      ≤ 2 * Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) := by
  have he : {G | t ≤ |deg G i - dbar β i|} =
      {G | t ≤ 1 * (deg G i - dbar β i)} ∪
      {G | t ≤ (-1) * (deg G i - dbar β i)} := by
    ext G
    simp [le_abs]
  rw [he]
  calc
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) +
        Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) :=
      add_le_add (degree_tail_signed β i t ht 1 (Or.inl rfl))
        (degree_tail_signed β i t ht (-1) (Or.inr rfl))
    _ = _ := by ring

theorem degree_uniform_tail {n : ℕ} (β : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (betaModel β).real {G | ∃ i, t ≤ |deg G i - dbar β i|}
      ≤ (n : ℝ) * (2 * Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ))) := by
  have he : {G | ∃ i, t ≤ |deg G i - dbar β i|} =
      ⋃ i, {G | t ≤ |deg G i - dbar β i|} := by ext G; simp
  rw [he]
  calc
    _ ≤ ∑ i : Fin n, (betaModel β).real {G | t ≤ |deg G i - dbar β i|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, 2 * Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum (fun i _ => degree_abs_tail β i t ht)
    _ = _ := by simp

theorem degree_uniform_half_threshold {n : ℕ} (β : Fin n → ℝ) (hn : 2 ≤ n) :
    (betaModel β).real {G | ∃ i,
      Real.sqrt (6 * (n : ℝ) * Real.log n) / 2 ≤ |deg G i - dbar β i|}
      ≤ 2 / (n : ℝ)^2 := by
  let t := Real.sqrt (6 * (n : ℝ) * Real.log n) / 2
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hd : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hdle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsq : t^2 = 6 * (n : ℝ) * Real.log n / 4 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have he : -2 * t^2 / ((n - 1 : ℕ) : ℝ) ≤ -3 * Real.log n := by
    apply (div_le_iff₀ hd).2
    rw [hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hdle) hl]
  change (betaModel β).real {G | ∃ i, t ≤ |deg G i - dbar β i|} ≤ _
  calc
    _ ≤ (n : ℝ) * (2 * Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ))) :=
      degree_uniform_tail β t ht
    _ ≤ (n : ℝ) * (2 * Real.exp (-3 * Real.log n)) := by gcongr
    _ = _ := by
      rw [show -3 * Real.log (n : ℝ) = -(3 * Real.log (n : ℝ)) by ring,
        Real.exp_neg, show (3 : ℝ) = (3 : ℕ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn0]
      field_simp

end
end GivenDegreeSeq.MLE
#print axioms GivenDegreeSeq.MLE.bitsEquiv

#print axioms GivenDegreeSeq.MLE.betaModel_map_bits

#print axioms GivenDegreeSeq.MLE.betaModel_probability
#print axioms GivenDegreeSeq.MLE.betaModel_edge_marginal
#print axioms GivenDegreeSeq.MLE.star_edges_independent

#print axioms GivenDegreeSeq.MLE.starIndicator_mean
#print axioms GivenDegreeSeq.MLE.degree_star_sum
#print axioms GivenDegreeSeq.MLE.star_centered_subgaussian

#print axioms GivenDegreeSeq.MLE.degree_abs_tail
#print axioms GivenDegreeSeq.MLE.degree_uniform_tail

#print axioms GivenDegreeSeq.MLE.degree_uniform_half_threshold
open MeasureTheory
open scoped ENNReal
namespace DegreeLikelihood

theorem uniform_good_event (n : ℕ) (hn : 2 ≤ n) (β : Fin n → ℝ) :
    ENNReal.ofReal (1 - 2 / (n : ℝ)^2) ≤
      betaModel β {G | ∀ i, |deg G i - dbar β i| ≤
          Real.sqrt (6 * (n : ℝ) * Real.log n)/2} := by
  let t := Real.sqrt (6 * (n : ℝ) * Real.log n)/2
  let bad : Set (SimpleGraph (Fin n)) := {G | ∃ i, t ≤ |deg G i - dbar β i|}
  have hb : (betaModel β).real bad ≤ 2/(n : ℝ)^2 :=
    GivenDegreeSeq.MLE.degree_uniform_half_threshold β hn
  have hfinite : betaModel β bad ≠ ∞ := measure_ne_top _ _
  have hb' : betaModel β bad ≤ ENNReal.ofReal (2/(n : ℝ)^2) := by
    rw [← ofReal_measureReal hfinite]
    exact ENNReal.ofReal_le_ofReal hb
  have hsub : badᶜ ⊆ {G | ∀ i, |deg G i - dbar β i| ≤ t} := by
    intro G hG i
    have hG' : G ∉ bad := hG
    exact (lt_of_not_ge (fun h => hG' ⟨i,h⟩)).le
  apply le_trans ?_ (measure_mono hsub)
  rw [measure_compl (Set.to_countable bad).measurableSet hfinite, measure_univ,
    ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  exact tsub_le_tsub_left hb' _

end DegreeLikelihood

open GivenDegreeSeq.MLE in
theorem solution :
    ∀ L : ℝ, 0 ≤ L → ∃ C c₁ c₂ : ℝ, 0 < C ∧ c₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ c₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c₃ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ n : ℕ, C < (n : ℝ) → ∀ β : Fin n → ℝ, (∀ i, |β i| ≤ L) →
          ENNReal.ofReal (1 - 2 / (n : ℝ) ^ 2) ≤
            betaModel β {G | (∀ i, c₂ * ((n : ℝ) - 1) ≤ deg G i ∧ deg G i ≤ c₁ * ((n : ℝ) - 1)) ∧
              ∀ B : Finset (Fin n), c * (n : ℝ) ≤ (B.card : ℝ) →
                (c₃ - Real.sqrt (6 * Real.log n / n)) * (n : ℝ) ^ 2 ≤ slack (deg G) B} :=
  DegreeLikelihood.lemma_4_2_from_uniform_concentration DegreeLikelihood.uniform_good_event

#print axioms DegreeLikelihood.uniform_good_event
#print axioms solution
