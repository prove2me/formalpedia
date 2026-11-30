-- Prove2me | solution 1 for MetricMatchingDistortion.ps_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:40:35.989209+00:00
-- url     : https://prove2.me/submissions/deacfdc8-b0f3-406f-b047-a9269425587e

import Mathlib
import Definitions.hex_84.hex_6f.Def_MetricMatchingDistortion_psAlloc
import Definitions.hex_c1.hex_ba.Def_MetricMatchingDistortion_IsPartialFractionalMatching
import Definitions.hex_73.hex_f6.Def_MetricMatchingDistortion_IsConsistentPseudometric
import Definitions.hex_2f.hex_09.Def_MetricMatchingDistortion_matchingCost

open MetricMatchingDistortion ExAnteExPost.RPS Finset

namespace MMD_PS

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n : ℕ} [NeZero n]

/-- available items of a state -/
def avail (s : EatState (Fin n) (Fin n)) : Finset (Fin n) := univ.filter fun g => 0 < s.rem g

/-- which item each agent eats, on an available set -/
def eS (pick : PickRule (Fin n) (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n → Fin n :=
  fun i => pick i S hS

def kS (pick : PickRule (Fin n) (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) (g : Fin n) : ℕ :=
  (univ.filter fun i => eS pick S hS i = g).card

lemma eS_congr (pick : PickRule (Fin n) (Fin n)) {S S' : Finset (Fin n)} (h : S = S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) : eS pick S hS = eS pick S' hS' := by
  subst h; rfl

lemma kS_congr (pick : PickRule (Fin n) (Fin n)) {S S' : Finset (Fin n)} (h : S = S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) : kS pick S hS = kS pick S' hS' := by
  subst h; rfl

/-- time to the next event -/
noncomputable def Δ (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (h : (avail s).Nonempty) : ℝ :=
  (univ.image (eS pick (avail s) h)).inf' (univ_nonempty.image _)
    fun g => s.rem g / (kS pick (avail s) h g : ℝ)

/-- advancing a state by `δ` along the current eating direction -/
noncomputable def adv (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (h : (avail s).Nonempty) (δ : ℝ) : EatState (Fin n) (Fin n) :=
  ⟨fun g => s.rem g - (kS pick (avail s) h g : ℝ) * δ,
    fun i g => s.X i g + if eS pick (avail s) h i = g then δ else 0, s.τ - δ⟩

lemma mem_avail (s : EatState (Fin n) (Fin n)) (g : Fin n) : g ∈ avail s ↔ 0 < s.rem g := by
  simp [avail]

lemma adv_rem (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (h : (avail s).Nonempty) (δ : ℝ) (g : Fin n) :
    (adv pick s h δ).rem g = s.rem g - (kS pick (avail s) h g : ℝ) * δ := rfl

lemma eatStep_active (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (hτ : 0 < s.τ) (h : (avail s).Nonempty) :
    eatStep pick s = adv pick s h (min s.τ (Δ pick s h)) := by
  unfold eatStep
  exact dif_pos (show 0 < s.τ ∧ (univ.filter fun g => 0 < s.rem g).Nonempty from ⟨hτ, h⟩)

lemma eatStep_inactive (pick : PickRule (Fin n) (Fin n)) (s : EatState (Fin n) (Fin n))
    (h : ¬ (0 < s.τ ∧ (avail s).Nonempty)) : eatStep pick s = s := by
  unfold eatStep
  exact dif_neg h

def GoodPick (pick : PickRule (Fin n) (Fin n)) : Prop := ∀ i S (hS : S.Nonempty), pick i S hS ∈ S

lemma rankPick_good (rk : Ranking n) : GoodPick (rankPick rk) := by
  intro i S hS
  unfold rankPick
  have := Finset.min'_mem (S.image (rk i)) (hS.image _)
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 this
  rw [← hbe]; simpa using hb

variable {pick : PickRule (Fin n) (Fin n)}

lemma kS_pos (hp : GoodPick pick) (S : Finset (Fin n)) (hS : S.Nonempty) (g : Fin n)
    (hg : g ∈ univ.image (eS pick S hS)) : 0 < kS pick S hS g := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hg
  unfold kS
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

lemma kS_zero (S : Finset (Fin n)) (hS : S.Nonempty) (g : Fin n)
    (hg : g ∉ univ.image (eS pick S hS)) : kS pick S hS g = 0 := by
  unfold kS
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact hg (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)

lemma image_sub_avail (hp : GoodPick pick) (S : Finset (Fin n)) (hS : S.Nonempty) :
    univ.image (eS pick S hS) ⊆ S := by
  intro g hg
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hg
  rw [← hi]; exact hp i S hS

lemma Δ_pos (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty) :
    0 < Δ pick s h := by
  unfold Δ
  rw [Finset.lt_inf'_iff]
  intro g hg
  have hk := kS_pos hp _ h g hg
  have hr : 0 < s.rem g := by
    have := image_sub_avail hp _ h hg
    simpa [avail] using this
  positivity

lemma Δ_le (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty) (g : Fin n)
    (hg : g ∈ univ.image (eS pick (avail s) h)) :
    Δ pick s h ≤ s.rem g / (kS pick (avail s) h g : ℝ) :=
  Finset.inf'_le _ hg

lemma exists_argmin (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty) :
    ∃ g ∈ univ.image (eS pick (avail s) h),
      Δ pick s h = s.rem g / (kS pick (avail s) h g : ℝ) :=
  Finset.exists_mem_eq_inf' _ _

/-- new remaining is nonneg on items, if δ ≤ Δ -/
lemma adv_rem_nonneg (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty)
    (hrem : ∀ g, 0 ≤ s.rem g) {δ : ℝ} (hδ : δ ≤ Δ pick s h) (g : Fin n) :
    0 ≤ (adv pick s h δ).rem g := by
  simp only [adv]
  by_cases hg : g ∈ univ.image (eS pick (avail s) h)
  · have hk : (0 : ℝ) < kS pick (avail s) h g := by exact_mod_cast kS_pos hp _ h g hg
    have := (hδ.trans (Δ_le s h g hg))
    rw [le_div_iff₀ hk] at this
    linarith
  · rw [kS_zero _ h g hg]; simp [hrem g]

/-- partial advance keeps available set -/
lemma adv_avail_lt (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (h : (avail s).Nonempty)
    (hrem : ∀ g, 0 ≤ s.rem g) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Δ pick s h) :
    avail (adv pick s h δ) = avail s := by
  ext g
  rw [mem_avail, mem_avail, adv_rem]
  by_cases hg : g ∈ univ.image (eS pick (avail s) h)
  · have hk : (0 : ℝ) < kS pick (avail s) h g := by exact_mod_cast kS_pos hp _ h g hg
    have h1 := (lt_of_lt_of_le hδ (Δ_le s h g hg))
    rw [lt_div_iff₀ hk] at h1
    have h2 : 0 < s.rem g := by
      have := image_sub_avail hp _ h hg
      simpa [avail] using this
    have h3 : 0 ≤ (kS pick (avail s) h g : ℝ) * δ := by positivity
    constructor <;> intro _ <;> linarith
  · rw [kS_zero _ h g hg]; simp

/-- full advance shrinks the available set -/
lemma adv_avail_full (hp : GoodPick pick) (s : EatState (Fin n) (Fin n))
    (h : (avail s).Nonempty) : (avail (adv pick s h (Δ pick s h))).card < (avail s).card := by
  apply Finset.card_lt_card
  obtain ⟨g, hg, hgeq⟩ := exists_argmin (pick := pick) s h
  have hk : (0 : ℝ) < kS pick (avail s) h g := by exact_mod_cast kS_pos hp _ h g hg
  have hΔ := Δ_pos hp s h
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨g, image_sub_avail hp _ h hg, ?_⟩
  · intro x hx
    rw [mem_avail, adv_rem] at hx
    rw [mem_avail]
    have : (0 : ℝ) ≤ (kS pick (avail s) h x : ℝ) * Δ pick s h := by positivity
    linarith
  · rw [mem_avail, adv_rem, hgeq, mul_div_cancel₀ _ hk.ne']
    simp

/-- the run -/
noncomputable def run (pick : PickRule (Fin n) (Fin n)) (N : ℕ) (s : EatState (Fin n) (Fin n)) :
    EatState (Fin n) (Fin n) := (eatStep pick)^[N] s

def Term (s : EatState (Fin n) (Fin n)) : Prop := ¬ (0 < s.τ ∧ (avail s).Nonempty)

lemma run_term (s : EatState (Fin n) (Fin n)) (hs : Term s) (N : ℕ) : run pick N s = s := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold run at *
    rw [Function.iterate_succ_apply', ih, eatStep_inactive pick s hs]

lemma run_succ (N : ℕ) (s : EatState (Fin n) (Fin n)) :
    run pick (N + 1) s = run pick N (eatStep pick s) := by
  unfold run; rw [Function.iterate_succ_apply]

lemma run_add (N M : ℕ) (s : EatState (Fin n) (Fin n)) :
    run pick (N + M) s = run pick N (run pick M s) := by
  unfold run; rw [Function.iterate_add_apply]

/-- stabilization: after `#avail + 1` steps the state is terminal -/
lemma term_after (hp : GoodPick pick) : ∀ (c : ℕ) (s : EatState (Fin n) (Fin n)),
    (avail s).card ≤ c → ∀ N, c + 1 ≤ N → Term (run pick N s) := by
  intro c
  induction c with
  | zero =>
    intro s hs N hN
    have he : avail s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    have ht : Term s := by
      intro ⟨_, h⟩; rw [he] at h; exact Finset.not_nonempty_empty h
    rw [run_term s ht]; exact ht
  | succ c ih =>
    intro s hs N hN
    by_cases ht : Term s
    · rw [run_term s ht]; exact ht
    · have ht' : 0 < s.τ ∧ (avail s).Nonempty := not_not.1 ht
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [run_succ, eatStep_active pick s ht'.1 ht'.2]
      rcases le_or_gt s.τ (Δ pick s ht'.2) with hle | hlt
      · rw [min_eq_left hle]
        have hT : Term (adv pick s ht'.2 s.τ) := by
          intro ⟨h1, _⟩; simp [adv] at h1
        rw [run_term _ hT]; exact hT
      · rw [min_eq_right hlt.le]
        exact ih _ (by have := adv_avail_full hp s ht'.2; omega) N' (by omega)

lemma card_avail_le (s : EatState (Fin n) (Fin n)) : (avail s).card ≤ n := by
  calc (avail s).card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

lemma term_fin (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) : Term (run pick (n + 1) s) :=
  term_after hp n s (card_avail_le s) (n + 1) le_rfl

lemma run_stable (hp : GoodPick pick) (s : EatState (Fin n) (Fin n)) (c : ℕ)
    (hc : (avail s).card ≤ c) (N M : ℕ) (hN : c + 1 ≤ N) (hM : N ≤ M) :
    run pick M s = run pick N s := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + N := ⟨M - N, by omega⟩
  rw [run_add, run_term _ (term_after hp c s hc N hN)]

/-! ## Invariants -/

def Inv (c : ℝ) (s : EatState (Fin n) (Fin n)) : Prop :=
  (∀ g, s.rem g = 1 - ∑ i, s.X i g) ∧ (∀ i, ∑ g, s.X i g = c - s.τ) ∧ (∀ i g, 0 ≤ s.X i g) ∧
    (∀ g, 0 ≤ s.rem g) ∧ 0 ≤ s.τ

lemma sum_ite_e (S : Finset (Fin n)) (hS : S.Nonempty) (g : Fin n) (δ : ℝ) :
    ∑ i, (if eS pick S hS i = g then δ else 0) = (kS pick S hS g : ℝ) * δ := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma inv_step (hp : GoodPick pick) {c : ℝ} (s : EatState (Fin n) (Fin n)) (hs : Inv c s) :
    Inv c (eatStep pick s) := by
  by_cases ht : Term s
  · rw [eatStep_inactive pick s ht]; exact hs
  have ht' : 0 < s.τ ∧ (avail s).Nonempty := not_not.1 ht
  rw [eatStep_active pick s ht'.1 ht'.2]
  have hΔ := Δ_pos hp s ht'.2
  set δ := min s.τ (Δ pick s ht'.2) with hδ
  have hδ0 : 0 ≤ δ := le_min ht'.1.le hΔ.le
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨fun g => ?_, fun i => ?_, fun i g => ?_, fun g => ?_, ?_⟩
  · simp only [adv]
    rw [Finset.sum_add_distrib, sum_ite_e, h1 g]; ring
  · simp only [adv]
    rw [Finset.sum_add_distrib, h2 i, Finset.sum_ite_eq]
    simp; ring
  · simp only [adv]
    have := h3 i g
    split_ifs <;> linarith
  · exact adv_rem_nonneg hp s ht'.2 h4 (min_le_right _ _) g
  · simp only [adv]; linarith [min_le_left s.τ (Δ pick s ht'.2)]

lemma inv_run (hp : GoodPick pick) {c : ℝ} (N : ℕ) (s : EatState (Fin n) (Fin n)) (hs : Inv c s) :
    Inv c (run pick N s) := by
  induction N generalizing s with
  | zero => exact hs
  | succ N ih => rw [run_succ]; exact ih _ (inv_step hp s hs)

/-- a terminal state with the invariant and `c ≤ 1` has used all its time -/
lemma term_tau {c : ℝ} (hc : c ≤ 1) (s : EatState (Fin n) (Fin n)) (hs : Inv c s) (ht : Term s) :
    s.τ = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  by_contra hne
  have hpos : 0 < s.τ := lt_of_le_of_ne h5 (Ne.symm hne)
  have hemp : ¬ (avail s).Nonempty := fun h => ht ⟨hpos, h⟩
  have hz : ∀ g, s.rem g = 0 := by
    intro g
    by_contra hg
    exact hemp ⟨g, by simp [avail]; exact lt_of_le_of_ne (h4 g) (Ne.symm hg)⟩
  have hsum : ∑ g, ∑ i, s.X i g = n := by
    have : ∀ g, ∑ i, s.X i g = 1 := fun g => by linarith [h1 g, hz g]
    simp [this]
  rw [Finset.sum_comm] at hsum
  simp_rw [h2] at hsum
  simp at hsum
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have : c - s.τ = 1 := by
    have := hsum; field_simp at this; nlinarith
  linarith

/-! ## psAlloc -/

def start (t : ℝ) : EatState (Fin n) (Fin n) := ⟨fun _ => 1, fun _ _ => 0, t⟩

lemma inv_start (t : ℝ) (ht : 0 ≤ t) : Inv t (start (n := n) t) := by
  refine ⟨fun g => by simp [start], fun i => by simp [start], fun i g => by simp [start],
    fun g => by simp [start], ht⟩

/-- the final state at time t -/
noncomputable def St (rk : Ranking n) (t : ℝ) : EatState (Fin n) (Fin n) :=
  run (rankPick rk) (n + 1) (start t)

lemma psAlloc_eq (rk : Ranking n) (t : ℝ) : psAlloc rk t = (St rk t).X := rfl

lemma St_inv (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) : Inv t (St rk t) :=
  inv_run (rankPick_good rk) _ _ (inv_start t ht0)

lemma St_tau (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (St rk t).τ = 0 :=
  term_tau ht1 _ (St_inv rk t ht0) (term_fin (rankPick_good rk) _)

lemma remaining_eq (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (b : Fin n) :
    remaining rk t b = (St rk t).rem b := by
  unfold remaining; rw [psAlloc_eq, (St_inv rk t ht0).1 b]

lemma ps_rows (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : Fin n) :
    ∑ b, psAlloc rk t a b = t := by
  rw [psAlloc_eq, (St_inv rk t ht0).2.1 a, St_tau rk t ht0 ht1]; ring

lemma ps_partial (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsPartialFractionalMatching (psAlloc rk t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := St_inv rk t ht0
  refine ⟨h3, fun a => by rw [ps_rows rk t ht0 ht1]; exact ht1, fun b => ?_⟩
  rw [psAlloc_eq]; linarith [h1 b, h4 b]

lemma ps_remaining_sum (rk : Ranking n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ b, remaining rk t b = n * (1 - t) := by
  unfold remaining
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [ps_rows rk t ht0 ht1]
  simp; ring

theorem ps_mass_thm (rk : Ranking n) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsPartialFractionalMatching (psAlloc rk t) ∧ (∀ a, ∑ b, psAlloc rk t a b = t) ∧
        ∑ b, remaining rk t b = n * (1 - t)) ∧
      ∀ k : ℝ, 0 < k → k ≤ n → unmatchedMass (psAlloc rk (1 - k / n)) = k := by
  refine ⟨fun t ht0 ht1 => ⟨ps_partial rk t ht0 ht1, ps_rows rk t ht0 ht1,
    ps_remaining_sum rk t ht0 ht1⟩, fun k hk0 hkn => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : k / n ≤ 1 := (div_le_one hn).2 hkn
  have h0 : 0 < k / n := div_pos hk0 hn
  unfold unmatchedMass
  have hr : ∀ a, ∑ b, psAlloc rk (1 - k / n) a b = 1 - k / n :=
    ps_rows rk _ (by linarith) (by linarith)
  rw [Finset.sum_congr rfl fun a _ => hr a]
  simp
  field_simp

end

end MMD_PS

open MetricMatchingDistortion in
theorem solution (n : ℕ) [NeZero n] (rk : Ranking n) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsPartialFractionalMatching (psAlloc rk t) ∧ (∀ a, ∑ b, psAlloc rk t a b = t) ∧
        ∑ b, remaining rk t b = n * (1 - t)) ∧
      ∀ k : ℝ, 0 < k → k ≤ n → unmatchedMass (psAlloc rk (1 - k / n)) = k :=
  MMD_PS.ps_mass_thm rk
