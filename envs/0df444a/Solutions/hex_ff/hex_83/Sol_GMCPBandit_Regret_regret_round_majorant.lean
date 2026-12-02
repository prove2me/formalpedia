-- Prove2me | solution 1 for GMCPBandit.Regret.regret_round_majorant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:56:48.545937+00:00
-- url     : https://prove2.me/submissions/bb2a4ce9-048d-4447-aa89-c3e6dd4d8314

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_98.hex_1b.Thm_GMCPBandit_Regret_shortlist_margin_majorant
import Theorems.hex_c4.hex_b7.Thm_GMCPBandit_Regret_lemma_EC_10_1
import Theorems.hex_98.hex_79.Thm_GMCPBandit_Regret_meanFn_abs_le
import Theorems.hex_85.hex_21.Thm_GMCPBandit_Regret_estOn_excess_loss

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma rd_estOn_congr {d : ℕ} (sel : WLSelector d) (lam a : ℝ) (S : Finset ℕ)
    (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (h : ∀ s ∈ S, x s = x' s ∧ y s = y' s) :
    estOn sel lam a S x y = estOn sel lam a S x' y' := by
  unfold estOn
  split_ifs with hS
  · rfl
  · have : (fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i))) =
        (fun i => (x' (S.orderEmbOfFin rfl i), y' (S.orderEmbOfFin rfl i))) := by
      funext i
      have hm := S.orderEmbOfFin_mem rfl i
      rw [(h _ hm).1, (h _ hm).2]
    rw [this]

private lemma rd_hist_stable {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (x : ℕ → Fin d → ℝ) (r : ℕ → Fin K → ℝ)
    (v : ℕ → ℝ) (u : ℕ → Fin K) (t : ℕ) :
    ∀ s, s ≤ t → armHistory ν g sel tb θ x r v u t s = armHistory ν g sel tb θ x r v u s s := by
  induction t with
  | zero => intro s hs; rw [Nat.le_zero.mp hs]
  | succ t ih =>
    intro s hs
    by_cases h : s = t + 1
    · rw [h]
    · rw [armHistory.eq_2, Function.update_of_ne h]
      exact ih s (by omega)

private lemma rd_randomSet_congr1 {K : ℕ} (t0 : ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → v s = v' s ∧ u s = u' s) :
    randomSet t0 v u k t = randomSet t0 v' u' k t := by
  classical
  unfold randomSet explore
  refine Finset.filter_congr fun s hs => ?_
  have := h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  rw [this.1, this.2]

private lemma rd_wholeSet_congr1 {K : ℕ} (p p' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → p s = p' s) : wholeSet p k t = wholeSet p' k t := by
  classical
  unfold wholeSet
  refine Finset.filter_congr fun s hs => ?_
  rw [h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2]

private lemma rd_mem_randomSet {K : ℕ} (t0 : ℝ) (v : ℕ → ℝ) (u : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ randomSet t0 v u k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold randomSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma rd_mem_wholeSet {K : ℕ} (p : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ wholeSet p k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold wholeSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma rd_banditStep_congr1 {d K : ℕ} (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (t : ℕ) (ht : 1 ≤ t) (x x' : ℕ → Fin d → ℝ)
    (y y' : ℕ → ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (p p' : ℕ → Fin K)
    (hx : ∀ s, 1 ≤ s → s ≤ t → x s = x' s) (hy : ∀ s, 1 ≤ s → s + 1 ≤ t → y s = y' s)
    (hv : ∀ s, 1 ≤ s → s ≤ t → v s = v' s) (hu : ∀ s, 1 ≤ s → s ≤ t → u s = u' s)
    (hp : ∀ s, 1 ≤ s → s + 1 ≤ t → p s = p' s) :
    banditStep ν g sel tb θ t x y v u p = banditStep ν g sel tb θ t x' y' v' u' p' := by
  have hR : ∀ k, randomSet θ.t0 v u k (t - 1) = randomSet θ.t0 v' u' k (t - 1) := fun k =>
    rd_randomSet_congr1 _ _ _ _ _ k _ (fun s h1 hs => ⟨hv s h1 (by omega), hu s h1 (by omega)⟩)
  have hW : ∀ k, wholeSet p k (t - 1) = wholeSet p' k (t - 1) := fun k =>
    rd_wholeSet_congr1 _ _ k _ (fun s h1 hs => hp s h1 (by omega))
  have hβr : ∀ k, estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v u k (t - 1)) x y =
      estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v' u' k (t - 1)) x' y' := by
    intro k
    rw [hR k]
    refine rd_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := rd_mem_randomSet _ _ _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  have hβw : ∀ k, estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p k (t - 1)) x y =
      estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p' k (t - 1)) x' y' := by
    intro k
    rw [hW k]
    refine rd_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := rd_mem_wholeSet _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  unfold banditStep explore
  simp only [hβr, hβw, hv t ht le_rfl, hu t ht le_rfl, hx t ht le_rfl]

/-- the decision at round `t + 1` is one step of the algorithm on the history -/
private lemma rd_arm_step {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (t : ℕ) :
    arm ν g sel tb θ X R V A ω (t + 1) =
      banditStep ν g sel tb θ (t + 1) (fun s => X s ω)
        (fun s => R s ω (arm ν g sel tb θ X R V A ω s)) (fun s => V s ω) (fun s => A s ω)
        (armHistory ν g sel tb θ (fun s => X s ω) (fun s => R s ω) (fun s => V s ω)
          (fun s => A s ω) t) := by
  unfold arm
  rw [armHistory.eq_2, Function.update_self]
  refine rd_banditStep_congr1 ν g sel tb θ (t + 1) (by omega) _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ => rfl) (fun s h1 hs => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [rd_hist_stable ν g sel tb θ _ _ _ _ t s (by omega)]

private lemma rd_arm_explore {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (s : ℕ) (hs : 1 ≤ s) (hexp : explore θ.t0 (fun s => V s ω) s) :
    arm ν g sel tb θ X R V A ω s = A s ω := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [rd_arm_step]
  unfold banditStep
  simp [hexp]

/-- in an exploitation round the decision is the tie-broken argmax of the whole-sample
predictions over the shortlist built from the random-sample predictions -/
private lemma rd_arm_exploit {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (t : ℕ) (hexp : ¬ explore θ.t0 (fun s => V s ω) (t + 1)) :
    arm ν g sel tb θ X R V A ω (t + 1) =
      tb (fun k => meanFn ν g (X (t + 1) ω ⬝ᵥ betaWhole ν g sel tb θ X R V A k t ω))
        (Finset.univ.filter (fun i =>
          (⨆ j, meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω)) -
            θ.h / 2 ≤ meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A i t ω))) := by
  classical
  rw [rd_arm_step]
  have hr : ∀ j, estOn sel (lam1 θ.lam10 d (t + 1 - 1)) θ.a
      (randomSet θ.t0 (fun s => V s ω) (fun s => A s ω) j (t + 1 - 1)) (fun s => X s ω)
      (fun s => R s ω (arm ν g sel tb θ X R V A ω s)) =
      betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω := by
    intro j
    unfold betaRandom
    rw [Nat.add_sub_cancel]
    refine rd_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ⟨rfl, ?_⟩)
    have hmem := hs
    unfold randomSet at hmem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    rw [rd_arm_explore ν g sel tb θ X R V A ω s hmem.1.1 hmem.2.1, hmem.2.2]
  have hw : ∀ k, estOn sel (lam2 θ.lam20 d (t + 1 - 1)) θ.a
      (wholeSet (armHistory ν g sel tb θ (fun s => X s ω) (fun s => R s ω) (fun s => V s ω)
        (fun s => A s ω) t) k (t + 1 - 1)) (fun s => X s ω)
      (fun s => R s ω (arm ν g sel tb θ X R V A ω s)) =
      betaWhole ν g sel tb θ X R V A k t ω := by
    intro k
    unfold betaWhole
    rw [Nat.add_sub_cancel]
    have hW : wholeSet (armHistory ν g sel tb θ (fun s => X s ω) (fun s => R s ω)
        (fun s => V s ω) (fun s => A s ω) t) k t = wholeSet (arm ν g sel tb θ X R V A ω) k t := by
      refine rd_wholeSet_congr1 _ _ k t (fun s h1 hs => ?_)
      unfold arm
      exact rd_hist_stable ν g sel tb θ _ _ _ _ t s hs
    rw [hW]
    refine rd_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ⟨rfl, ?_⟩)
    have hmem := hs
    unfold wholeSet at hmem
    simp only [Finset.mem_filter] at hmem
    rw [hmem.2]
  unfold banditStep
  simp only [hexp, if_false]
  simp only [hr, hw]

end GMCPBandit.Regret

open GMCPBandit.Regret

open Classical in
theorem solution {Ω : Type*} {d K : ℕ} [NeZero K] (hK : 2 ≤ K) (𝒳 : Set (Fin d → ℝ))
    (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h pstar σ σ2 σ3 : ℝ) (Ko Ks : Finset (Fin K))
    (hglm : IsGLMFamily ν g Rmax) (hA1 : A1 𝒳 β xmax s Rmax βmin b)
    (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (hθh : θ.h = h) (ha : 0 < θ.a)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (hdom : ∀ s, 1 ≤ s → X s ω ∈ 𝒳) (hrew : ∀ s, 1 ≤ s → ∀ k, |R s ω k| ≤ Rmax)
    (t : ℕ) (hlam : 0 ≤ lam2 θ.lam20 d t) :
    (⨆ k, meanFn ν g (X (t + 1) ω ⬝ᵥ β k)) -
        meanFn ν g (X (t + 1) ω ⬝ᵥ β (arm ν g sel tb θ X R V A ω (t + 1))) ≤
      2 * Rmax * (if explore θ.t0 (fun s => V s ω) (t + 1) then 1 else 0) +
      2 * Rmax * (if ∃ j : Fin K, h / 4 <
          |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) -
            meanFn ν g (X (t + 1) ω ⬝ᵥ β j)| then 1 else 0) +
      ∑ i ∈ Ko, ∑ j ∈ Ko,
        (meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j)) *
          (if 0 < meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j) ∧
            meanFn ν g (X (t + 1) ω ⬝ᵥ β i) - meanFn ν g (X (t + 1) ω ⬝ᵥ β j) ≤
              Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax *
                l1 (betaWhole ν g sel tb θ X R V A i t ω - β i) +
              Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax *
                l1 (betaWhole ν g sel tb θ X R V A j t ω - β j) then 1 else 0) := by
  classical
  obtain ⟨hxmax, -, hRmax, -, hb, hdomx, -, -, hl1⟩ := id hA1
  obtain ⟨hh, -, -, hcover, hKs, -⟩ := id hA3
  set x := X (t + 1) ω with hx
  have hxd : x ∈ 𝒳 := hdom (t + 1) (by omega)
  set m : Fin K → ℝ := fun k => meanFn ν g (x ⬝ᵥ β k) with hm
  have habs : ∀ η, |meanFn ν g η| ≤ Rmax := meanFn_abs_le ν g Rmax hglm
  -- nonnegativity of the pair terms
  have hpair0 : ∀ i j (c : Prop) [Decidable c], 0 ≤ (m i - m j) * (if 0 < m i - m j ∧ c then 1 else 0) := by
    intro i j c _
    split_ifs with hc
    · rw [mul_one]; exact hc.1.le
    · rw [mul_zero]
  have hS0 : 0 ≤ ∑ i ∈ Ko, ∑ j ∈ Ko, (m i - m j) * (if 0 < m i - m j ∧
      m i - m j ≤ Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax *
                l1 (betaWhole ν g sel tb θ X R V A i t ω - β i) +
              Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax *
                l1 (betaWhole ν g sel tb θ X R V A j t ω - β j) then 1 else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpair0 i j _
  -- the per-round regret is at most `2 R_max`
  have hsup : (⨆ k, m k) ≤ Rmax := ciSup_le fun k => (abs_le.mp (habs _)).2
  have hle2 : (⨆ k, m k) - m (arm ν g sel tb θ X R V A ω (t + 1)) ≤ 2 * Rmax := by
    have := (abs_le.mp (habs (x ⬝ᵥ β (arm ν g sel tb θ X R V A ω (t + 1))))).1
    simp only [hm] at hsup ⊢; linarith
  by_cases hexp : explore θ.t0 (fun s => V s ω) (t + 1)
  · have h2 : 0 ≤ 2 * Rmax * (if ∃ j : Fin K, h / 4 <
          |meanFn ν g (x ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) -
            meanFn ν g (x ⬝ᵥ β j)| then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    rw [if_pos hexp]
    simp only [hm] at hle2 hS0
    linarith
  by_cases hacc : ∃ j : Fin K, h / 4 <
      |meanFn ν g (x ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) - meanFn ν g (x ⬝ᵥ β j)|
  · rw [if_neg hexp, if_pos hacc]
    simp only [hm] at hle2 hS0
    linarith
  rw [if_neg hexp, if_neg hacc]
  push Not at hacc
  rw [rd_arm_exploit ν g sel tb θ X R V A ω t hexp]
  set σ' := max σ σ2 with hσ'
  set Lc := Rmax * Real.exp (2 * σ' * xmax * b) * σ' * xmax with hLc
  have hA5' : A5 g Rmax b xmax σ σ' σ3 := by
    refine ⟨hA5.1, lt_of_lt_of_le hA5.2.1 (le_max_right _ _), hA5.2.2.1, fun r hr => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hA5.2.2.2 r hr
    exact ⟨h1, h2, fun η hη => ⟨(h3 η hη).1, lt_of_lt_of_le (h3 η hη).2.1 (le_max_right _ _),
      (h3 η hη).2.2⟩⟩
  have hf' : ∀ r ∈ Set.Icc (-Rmax) Rmax, ∀ η : ℝ, |η| ≤ b * xmax →
      |deriv (fun η => negLogDens g r η) η| ≤ σ' := fun r hr η hη =>
    ((hA5.2.2.2 r hr).2.2 η hη).1.trans (le_max_left _ _)
  have hσ'0 : 0 < σ' := lt_of_lt_of_le hA5.1 (le_max_left _ _)
  have hw : ∀ k ∈ Ko, |meanFn ν g (x ⬝ᵥ betaWhole ν g sel tb θ X R V A k t ω) - m k| ≤
      Lc * l1 (betaWhole ν g sel tb θ X R V A k t ω - β k) := by
    intro k _
    have hfeas : l1 (betaWhole ν g sel tb θ X R V A k t ω) ≤ b := by
      unfold betaWhole
      set W := wholeSet (arm ν g sel tb θ X R V A ω) k t
      rcases W.eq_empty_or_nonempty with hW | hW
      · unfold estOn; rw [if_pos hW]; simp [l1, hb.le]
      · refine (estOn_excess_loss g Rmax b sel hsel _ θ.a hlam ha W hW (fun s => X s ω)
          (fun s => R s ω k) (fun s hs => ?_) 0 (by simp [l1, hb.le])).1
        have h1 : 1 ≤ s := by
          unfold W wholeSet at hs; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
        exact abs_le.mp (hrew s h1 k)
    have hE := lemma_EC_10_1 𝒳 ν g β xmax s Rmax _ b σ σ' σ3 hglm hA1 hA5' hf' x hxd k _ hfeas
    have hl1d : l1 (betaWhole ν g sel tb θ X R V A k t ω - β k) ≤ 2 * b := by
      have h1 : l1 (betaWhole ν g sel tb θ X R V A k t ω - β k) ≤
          l1 (betaWhole ν g sel tb θ X R V A k t ω) + l1 (β k) := by
        unfold l1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by simpa using abs_sub _ _
      linarith [hl1 k]
    have hl0 : 0 ≤ l1 (betaWhole ν g sel tb θ X R V A k t ω - β k) :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [abs_sub_comm]
    refine hE.trans ?_
    have hexpm : Real.exp (σ' * xmax * l1 (betaWhole ν g sel tb θ X R V A k t ω - β k)) ≤
        Real.exp (2 * σ' * xmax * b) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hl1d (by positivity : (0:ℝ) ≤ σ' * xmax)
      linarith
    have := mul_le_mul_of_nonneg_left hexpm hRmax.le
    have h2 := mul_le_mul_of_nonneg_right this
      (by positivity : (0:ℝ) ≤ σ' * xmax * l1 (betaWhole ν g sel tb θ X R V A k t ω - β k))
    rw [hLc]
    calc _ = Rmax * Real.exp (σ' * xmax * l1 (betaWhole ν g sel tb θ X R V A k t ω - β k)) *
          (σ' * xmax * l1 (betaWhole ν g sel tb θ X R V A k t ω - β k)) := by ring
      _ ≤ Rmax * Real.exp (2 * σ' * xmax * b) *
          (σ' * xmax * l1 (betaWhole ν g sel tb θ X R V A k t ω - β k)) := h2
      _ = _ := by ring
  have hpart : ∀ k, k ∈ Ko ∨ k ∈ Ks := by
    intro k
    have : k ∈ Ko ∪ Ks := by rw [hcover]; exact Finset.mem_univ k
    exact Finset.mem_union.mp this
  have hKs' : ∀ k ∈ Ks, ∃ j, m k + θ.h < m j := by
    intro k hk
    have h1 := hKs k hk x hxd
    rw [hθh]
    unfold maxOther at h1
    haveI : Nonempty {j : Fin K // j ≠ k} := by
      by_cases hk0 : k = ⟨0, by omega⟩
      · exact ⟨⟨⟨1, by omega⟩, by rw [hk0]; simp [Fin.ext_iff]⟩⟩
      · exact ⟨⟨⟨0, by omega⟩, fun h => hk0 h.symm⟩⟩
    obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup (by simpa using h1)
    exact ⟨j.1, by simp only [hm]; linarith⟩
  have hr : ∀ k, |meanFn ν g (x ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A k t ω) - m k| ≤
      θ.h / 4 := fun k => by rw [hθh]; exact hacc k
  have key := shortlist_margin_majorant tb htb m
    (fun k => meanFn ν g (x ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A k t ω))
    (fun k => meanFn ν g (x ⬝ᵥ betaWhole ν g sel tb θ X R V A k t ω))
    (fun k => Lc * l1 (betaWhole ν g sel tb θ X R V A k t ω - β k)) θ.h Ko Ks hpart hKs' hr hw
  simp only [hm] at key
  linarith

