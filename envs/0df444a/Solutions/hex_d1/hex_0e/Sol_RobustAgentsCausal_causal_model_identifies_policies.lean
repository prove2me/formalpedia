-- Prove2me | solution 1 for RobustAgentsCausal.causal_model_identifies_policies
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:09:38.220368+00:00
-- url     : https://prove2.me/submissions/60566499-46b9-4556-aaf9-77912f2e16c5

import Mathlib
import Definitions.hex_bf.hex_9f.Def_RobustAgentsCausal_Basic

open MeasureTheory

namespace RobustAgentsCausal

theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (paD : Finset ι) :
    ∃ F : (ι → Finset ι) → ((i : ι) → Cfg k → Fin (k i) → ℝ) → (A → Cfg k → ℝ) → SoftInt k →
        Cfg k → A → ℝ,
      (∀ (pa : ι → Finset ι) (P : (i : ι) → Cfg k → Fin (k i) → ℝ), IsAcyclic pa → IsCPD pa P →
        ∀ (u : A → Cfg k → ℝ) (σ : SoftInt k), σ.IsCompatible pa →
          IsOptimal paD (softJoint P σ) u (F pa P u σ)) ∧
      (∀ (pa : ι → Finset ι) (P : (i : ι) → Cfg k → Fin (k i) → ℝ), IsAcyclic pa → IsCPD pa P →
        ∀ (u : A → Cfg k → ℝ) (σ : SoftInt k), σ.IsCompatible pa →
          ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
            ∀ (pa' : ι → Finset ι) (P' : (i : ι) → Cfg k → Fin (k i) → ℝ),
              IsAcyclic pa' → IsCPD pa' P' → (∀ i c v, |P' i c v - P i c v| ≤ ε) →
                IsDeltaOptimal (C * ε) paD (softJoint P σ) u (F pa' P' u σ)) := by
  classical
  have unitBound (g : A → ℝ) (hg : ∀ b, 0 ≤ g b)
      (hs : ∑ b, g b = 1) (b : A) : g b ≤ 1 :=
    hs ▸ Finset.single_le_sum (f := g) (fun i _ => hg i) (Finset.mem_univ b)
  have cpdBound {n : ℕ} (g : Fin n → ℝ) (hg : ∀ b, 0 ≤ g b)
      (hs : ∑ b, g b = 1) (b : Fin n) : g b ≤ 1 :=
    hs ▸ Finset.single_le_sum (f := g) (fun i _ => hg i) (Finset.mem_univ b)
  let K := {π : Cfg k → A → ℝ | IsPolicy paD π}
  have kc : IsClosed K := by
    change IsClosed {π : Cfg k → A → ℝ | (∀ c d, 0 ≤ π c d) ∧
      (∀ c, ∑ d, π c d = 1) ∧ ∀ c c', AgreeOn paD c c' → π c = π c'}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun c => isClosed_iInter fun d => ?_).inter
      ((isClosed_iInter fun c => ?_).inter (isClosed_iInter fun c => isClosed_iInter fun c' => isClosed_iInter fun _ => ?_))
    · exact isClosed_le continuous_const (show Continuous (fun π : Cfg k → A → ℝ => π c d) by fun_prop)
    · exact isClosed_eq (show Continuous (fun π : Cfg k → A → ℝ => ∑ d, π c d) by fun_prop) continuous_const
    · exact isClosed_eq (continuous_apply _) (continuous_apply _)
  have compact : IsCompact K := (isCompact_Icc (α := Cfg k → A → ℝ) (a := 0) (b := 1)).of_isClosed_subset kc (fun π h => ⟨h.1, fun c d => unitBound _ (h.1 c) (h.2.1 c) d⟩)
  have ne : K.Nonempty := by
    let a : A := Classical.arbitrary A
    exact ⟨fun _ d => if d = a then 1 else 0, fun _ _ => by dsimp only; split <;> norm_num,
      fun _ => by simp, fun _ _ _ => rfl⟩
  have opt (μ : Cfg k → ℝ) (u : A → Cfg k → ℝ) : ∃ π, IsOptimal paD μ u π := by
    obtain ⟨π, hp, hm⟩ := compact.exists_isMaxOn (f := expUtil μ u) ne
      (by unfold expUtil; fun_prop)
    exact ⟨π, hp, fun π' h => by simpa using hm h⟩
  choose G hG using opt
  refine ⟨fun _ P u σ => G (softJoint P σ) u, fun _ _ _ _ _ _ _ => hG _ _, ?_⟩
  intro pa P _ hP u σ hσ
  let B := fun c : Cfg k => ∑ d, |u d c|
  let M := (Fintype.card ι : ℝ) * ∑ c, B c
  refine ⟨2 * M, 1, zero_lt_one, ?_⟩
  intro ε hε _ pa' P' _ hP' he
  have prodBound (s : Finset ι) (g g' : ι → ℝ)
      (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (hg' : ∀ i, g' i ∈ Set.Icc (0 : ℝ) 1)
      (h : ∀ i, |g' i - g i| ≤ ε) :
      |(∏ i ∈ s, g' i) - ∏ i ∈ s, g i| ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hb : |∏ j ∈ s, g j| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (hg j).1)]
        exact Finset.prod_le_one (fun j _ => (hg j).1) (fun j _ => (hg j).2)
      calc
        _ = |g' i * ((∏ j ∈ s, g' j) - ∏ j ∈ s, g j) + (g' i - g i) * ∏ j ∈ s, g j| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 1 * (s.card * ε) + ε * 1 := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (by simpa [abs_of_nonneg (hg' i).1] using (hg' i).2) ih (abs_nonneg _) zero_le_one)
            (mul_le_mul (h i) hb (abs_nonneg _) hε)
        _ = _ := by push_cast; ring
  have jbound (c : Cfg k) : |softJoint P' σ c - softJoint P σ c| ≤ Fintype.card ι * ε := by
    apply prodBound
    · intro i
      split_ifs with hi
      · exact ⟨(hσ.1 i hi).1 _ _, cpdBound _ ((hσ.1 i hi).1 c) ((hσ.1 i hi).2.1 c) _⟩
      · exact ⟨(hP i).1 _ _, cpdBound _ ((hP i).1 c) ((hP i).2.1 c) _⟩
    · intro i
      split_ifs with hi
      · exact ⟨(hσ.1 i hi).1 _ _, cpdBound _ ((hσ.1 i hi).1 c) ((hσ.1 i hi).2.1 c) _⟩
      · exact ⟨(hP' i).1 _ _, cpdBound _ ((hP' i).1 c) ((hP' i).2.1 c) _⟩
    · intro i; split_ifs <;> simp_all
  have changeEU (π : Cfg k → A → ℝ) (hp : IsPolicy paD π) :
      |expUtil (softJoint P' σ) u π - expUtil (softJoint P σ) u π| ≤ M * ε := by
    unfold expUtil
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, ((Fintype.card ι : ℝ) * ε) * B c := by
        apply Finset.sum_le_sum
        intro c _
        rw [← sub_mul, abs_mul]
        apply mul_le_mul (jbound c) _ (abs_nonneg _) (by positivity)
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro d _
        rw [abs_mul, abs_of_nonneg (hp.1 c d)]
        exact mul_le_of_le_one_left (abs_nonneg _) (unitBound _ (hp.1 c) (hp.2.1 c) d)
      _ = _ := by rw [← Finset.mul_sum]; dsimp [M]; ring
  have ho := hG (softJoint P' σ) u
  refine ⟨ho.1, ?_⟩
  intro π hp
  have h₁ := (abs_le.mp (changeEU π hp)).1
  have h₂ := (abs_le.mp (changeEU _ ho.1)).2
  have h₃ := ho.2 π hp
  linarith

end RobustAgentsCausal
