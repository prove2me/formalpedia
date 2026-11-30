-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.credit_under_refinement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:32:24.572661+00:00
-- url     : https://prove2.me/submissions/f4e470bd-800f-42d8-b930-f7f38a918a37

import Mathlib
import Definitions.hex_73.hex_24.Def_AnonymousDirectedCounting_Exact_CandidateTest
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace L234
open scoped Classical
theorem vistaLevel_self : ∀ (t : ℕ) (s : History t), vistaLevel t s t = {s}
  | 0, s => rfl
  | t + 1, s => by unfold vistaLevel; rw [dif_pos rfl]
theorem vistaLevel_of_lt : ∀ (t : ℕ) (s : History t) (r : ℕ), t < r → vistaLevel t s r = ∅
  | 0, s, r, h => by
    cases r with
    | zero => omega
    | succ r => rfl
  | t + 1, s, r, h => by
    unfold vistaLevel
    rw [dif_neg (by omega)]
    rw [vistaLevel_of_lt t (parent s) r (by omega)]
    simp only [Finset.empty_union]
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨u, _, hu⟩ := hv
    rw [vistaLevel_of_lt t u r (by omega)] at hu
    simp at hu
theorem parent_mem_vistaLevel : ∀ (t : ℕ) (s : History t) (r : ℕ) (w : History (r + 1)),
    w ∈ vistaLevel t s (r + 1) → parent w ∈ vistaLevel t s r
  | 0, s, r, w, hw => by simp [vistaLevel] at hw
  | t + 1, s, r, w, hw => by
    by_cases hrt : r = t + 1
    · subst hrt
      rw [vistaLevel_of_lt _ _ _ (by omega)] at hw
      simp at hw
    unfold vistaLevel at hw
    by_cases hr : r + 1 = t + 1
    · have hrt : r = t := by omega
      subst hrt
      rw [dif_pos rfl] at hw
      simp only [Finset.mem_singleton] at hw
      subst hw
      unfold vistaLevel
      rw [dif_neg (by omega)]
      apply Finset.mem_union_left
      rw [vistaLevel_self]
      simp
    · rw [dif_neg hr] at hw
      unfold vistaLevel
      rw [dif_neg hrt]
      rcases Finset.mem_union.mp hw with h1 | h1
      · exact Finset.mem_union_left _ (parent_mem_vistaLevel t (parent s) r w h1)
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion] at h1 ⊢
        obtain ⟨u, hu, hwu⟩ := h1
        exact ⟨u, hu, parent_mem_vistaLevel t u r w hwu⟩
variable {n : ℕ} (G : NetworkModel n)
theorem parent_history (r : ℕ) (y : Fin n) :
    parent (history G (r + 1) y) = history G r y := rfl
theorem outLabel_history (r : ℕ) (y : Fin n) :
    outLabel (history G (r + 1) y) = outdegree G (r + 1) y := rfl
theorem redTails_history (r : ℕ) (y : Fin n) :
    redTails (history G (r + 1) y) =
      ∑ z : Fin n, Multiset.replicate (G.arcs (r + 1) z y) (history G r z) := rfl
theorem redMult_history (r : ℕ) (u : History r) (y : Fin n) :
    redMult u (history G (r + 1) y) = ∑ z ∈ fiberOf G r u, G.arcs (r + 1) z y := by
  unfold redMult
  rw [redTails_history, Multiset.count_sum']
  unfold fiberOf
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rw [Multiset.count_replicate]
theorem isLeaderNode_history : ∀ (r : ℕ) (y : Fin n),
    isLeaderNode (history G r y) = decide (y ∈ G.leaders)
  | 0, y => rfl
  | r + 1, _y => isLeaderNode_history r _y
theorem mem_fiberOf (r : ℕ) (v : History r) (y : Fin n) :
    y ∈ fiberOf G r v ↔ history G r y = v := by
  simp [fiberOf]
theorem fiberOf_subset_parent (r : ℕ) (v : History (r + 1)) :
    fiberOf G (r + 1) v ⊆ fiberOf G r (parent v) := by
  intro y hy
  rw [mem_fiberOf] at hy ⊢
  rw [← hy]; rfl
theorem fiberOf_disjoint (r : ℕ) (v w : History r) (h : v ≠ w) :
    Disjoint (fiberOf G r v) (fiberOf G r w) := by
  rw [Finset.disjoint_left]
  intro y hv hw
  rw [mem_fiberOf] at hv hw
  exact h (hv.symm.trans hw)
theorem agentLevel_subset : ∀ (t : ℕ) (x : Fin n) (r : ℕ) (v : History r),
    v ∈ vistaLevel t (history G t x) r → ∃ y, history G r y = v
  | 0, x, r, v, hv => by
    cases r with
    | zero =>
      simp only [vistaLevel, Finset.mem_singleton] at hv
      exact ⟨x, hv.symm⟩
    | succ r => simp [vistaLevel] at hv
  | t + 1, x, r, v, hv => by
    unfold vistaLevel at hv
    by_cases hr : r = t + 1
    · subst hr
      rw [dif_pos rfl] at hv
      simp only [Finset.mem_singleton] at hv
      exact ⟨x, hv.symm⟩
    · rw [dif_neg hr] at hv
      rcases Finset.mem_union.mp hv with h1 | h1
      · exact agentLevel_subset t x r v h1
      · rw [Finset.mem_biUnion] at h1
        obtain ⟨u, hu, hvu⟩ := h1
        have hu' : u ∈ redTails (history G (t + 1) x) := by simpa using hu
        rw [redTails_history] at hu'
        rw [Multiset.mem_sum] at hu'
        obtain ⟨z, -, hz⟩ := hu'
        have hzu : history G t z = u := (Multiset.eq_of_mem_replicate hz).symm
        subst hzu
        exact agentLevel_subset t z r v hvu
theorem fiberOf_nonempty_of_mem (t : ℕ) (x : Fin n) (r : ℕ) (v : History r)
    (hv : v ∈ agentLevel G t x r) : (fiberOf G r v).Nonempty := by
  obtain ⟨y, hy⟩ := agentLevel_subset G t x r v hv
  exact ⟨y, (mem_fiberOf G r v y).2 hy⟩
theorem anonymity_pos_of_mem (t : ℕ) (x : Fin n) (r : ℕ) (v : History r)
    (hv : v ∈ agentLevel G t x r) : 0 < anonymity G r v :=
  Finset.card_pos.2 (fiberOf_nonempty_of_mem G t x r v hv)
theorem card_unionFibers (r : ℕ) (A : Finset (History r)) :
    (unionFibers G r A).card = ∑ v ∈ A, anonymity G r v := by
  unfold unionFibers anonymity
  rw [Finset.card_biUnion]
  intro v _ w _ hvw
  exact fiberOf_disjoint G r v w hvw
theorem mem_childrenIn {t : ℕ} (s : History t) (i : ℕ) (u : History i) (v : History (i + 1)) :
    v ∈ childrenIn s i u ↔ v ∈ vistaLevel t s (i + 1) ∧ parent v = u := by
  simp [childrenIn]
theorem sum_anonymity_children_le {t : ℕ} (s : History t) (i : ℕ) (u : History i) :
    ∑ v ∈ childrenIn s i u, anonymity G (i + 1) v ≤ anonymity G i u := by
  rw [← card_unionFibers]
  apply Finset.card_le_card
  intro y hy
  unfold unionFibers at hy
  rw [Finset.mem_biUnion] at hy
  obtain ⟨v, hv, hyv⟩ := hy
  have := fiberOf_subset_parent G i v hyv
  rw [(mem_childrenIn s i u v).1 hv |>.2] at this
  exact this
end L234
end AnonymousDirectedCounting.Exact
namespace AnonymousDirectedCounting.Exact
namespace L234
open scoped Classical
theorem min_add_one_le (a b : ℚ) : min (a - 1) b + 1 ≤ a := by
  have := min_le_left (a - 1) b; linarith
theorem sum_min_add_card_le {ι : Type*} (s : Finset ι) (a b : ι → ℚ) :
    (∑ i ∈ s, min (a i - 1) (b i)) + s.card ≤ ∑ i ∈ s, a i := by
  have : (∑ i ∈ s, min (a i - 1) (b i)) + s.card = ∑ i ∈ s, (min (a i - 1) (b i) + 1) := by
    rw [Finset.sum_add_distrib]; simp
  rw [this]
  exact Finset.sum_le_sum fun i _ => min_add_one_le (a i) (b i)
theorem sum_min_le {ι : Type*} (s : Finset ι) (a b : ι → ℚ) (A B : ℚ) (hne : s.Nonempty)
    (ha : ∑ i ∈ s, a i ≤ A) (hb : ∑ i ∈ s, b i = B) :
    ∑ i ∈ s, min (a i - 1) (b i) ≤ min (A - 1) B := by
  have h1 := sum_min_add_card_le s a b
  have hc : (1 : ℚ) ≤ s.card := by exact_mod_cast Finset.card_pos.2 hne
  have h2 : ∑ i ∈ s, min (a i - 1) (b i) ≤ ∑ i ∈ s, b i :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  exact le_min (by linarith) (by linarith)
theorem sum_min_rigid {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℚ) (A B : ℚ)
    (ha : ∑ i ∈ s, a i ≤ A) (hb : ∑ i ∈ s, b i = B)
    (heq : ∑ i ∈ s, min (a i - 1) (b i) = min (A - 1) B)
    (j : ι) (hj : j ∈ s) (hsat : a j ≤ b j) :
    s = {j} ∧ a j = A ∧ b j = B := by
  have hstrict : ∑ i ∈ s, min (a i - 1) (b i) < ∑ i ∈ s, b i := by
    apply Finset.sum_lt_sum (fun i _ => min_le_right _ _)
    refine ⟨j, hj, ?_⟩
    have := min_le_left (a j - 1) (b j); linarith
  have hmin : min (A - 1) B = A - 1 := by
    rcases min_choice (A - 1) B with h | h
    · exact h
    · rw [h] at heq; linarith
  have h1 := sum_min_add_card_le s a b
  have hcard : s.card = 1 := by
    have hc : (1 : ℚ) ≤ s.card := by exact_mod_cast Finset.card_pos.2 ⟨j, hj⟩
    have : (s.card : ℚ) ≤ 1 := by linarith
    have : s.card ≤ 1 := by exact_mod_cast this
    have : 1 ≤ s.card := Finset.card_pos.2 ⟨j, hj⟩
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hji : j = i := by simpa [hi] using hj
  subst hji
  refine ⟨hi, ?_, ?_⟩
  · simp only [hi, Finset.sum_singleton] at ha heq
    have := min_le_left (a j - 1) (b j)
    linarith
  · simpa [hi] using hb
variable {n : ℕ} (G : NetworkModel n)
theorem lemma2 (hG : Admissible G)
    (k m t : ℕ) (x : Fin n) (h : ℕ) (b : (r : ℕ) → History r → ℚ)
    (hpass : PassesStepsOneToFour G.leaders.card k m (history G t x) h b)
    (i : ℕ) (hi : i + 1 ≤ h) (u : History i) (hu : u ∈ agentLevel G t x i) :
    ∑ v ∈ childrenIn (history G t x) i u, credit G b (i + 1) v ≤ credit G b i u ∧
      (∑ v ∈ childrenIn (history G t x) i u, credit G b (i + 1) v = credit G b i u →
        (∃ v ∈ childrenIn (history G t x) i u, (anonymity G (i + 1) v : ℚ) ≤ b (i + 1) v) →
          ∃ v₁, childrenIn (history G t x) i u = {v₁} ∧
            fiberOf G (i + 1) v₁ = fiberOf G i u ∧ b (i + 1) v₁ = b i u) := by
  have hk : h ≤ k := hpass.anchor_le
  have hprop := hpass.propagated i (by omega) u hu
  have hne := hpass.has_child i (by omega) u hu
  have haN := sum_anonymity_children_le G (history G t x) i u
  have ha : ∑ v ∈ childrenIn (history G t x) i u, (anonymity G (i + 1) v : ℚ) ≤
      (anonymity G i u : ℚ) := by exact_mod_cast haN
  have hb : ∑ v ∈ childrenIn (history G t x) i u, b (i + 1) v = b i u := hprop.symm
  refine ⟨?_, ?_⟩
  · exact sum_min_le _ _ _ _ _ hne ha hb
  · intro heq ⟨j, hj, hsat⟩
    obtain ⟨hs, haj, hbj⟩ := sum_min_rigid _ (fun v => (anonymity G (i + 1) v : ℚ))
      (fun v => b (i + 1) v) _ _ ha hb heq j hj hsat
    refine ⟨j, hs, ?_, hbj⟩
    have hpar : parent j = u := ((mem_childrenIn (history G t x) i u j).1 hj).2
    have hsub : fiberOf G (i + 1) j ⊆ fiberOf G i u := hpar ▸ fiberOf_subset_parent G i j
    have hcard : (fiberOf G (i + 1) j).card = (fiberOf G i u).card := by
      have : anonymity G (i + 1) j = anonymity G i u := by exact_mod_cast haj
      exact this
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
end L234
end AnonymousDirectedCounting.Exact
open AnonymousDirectedCounting.Exact in
theorem solution {n : ℕ} (G : NetworkModel n) (hG : Admissible G)
    (k m t : ℕ) (x : Fin n) (h : ℕ) (b : (r : ℕ) → History r → ℚ)
    (hpass : PassesStepsOneToFour G.leaders.card k m (history G t x) h b)
    (i : ℕ) (hi : i + 1 ≤ h) (u : History i) (hu : u ∈ agentLevel G t x i) :
    ∑ v ∈ childrenIn (history G t x) i u, credit G b (i + 1) v ≤ credit G b i u ∧
      (∑ v ∈ childrenIn (history G t x) i u, credit G b (i + 1) v = credit G b i u →
        (∃ v ∈ childrenIn (history G t x) i u, (anonymity G (i + 1) v : ℚ) ≤ b (i + 1) v) →
          ∃ v₁, childrenIn (history G t x) i u = {v₁} ∧
            fiberOf G (i + 1) v₁ = fiberOf G i u ∧ b (i + 1) v₁ = b i u) :=
  L234.lemma2 G hG k m t x h b hpass i hi u hu
