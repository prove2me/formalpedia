-- Prove2me | solution 1 for FulfillFlex.local_spillover_fulfillment
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T23:03:18.78662+00:00
-- url     : https://prove2.me/submissions/029edc86-c6ef-4f36-98ca-749435bc7099

import Mathlib
import Definitions.hex_5c.hex_1a.Def_FulfillFlex_Assumption1
import Definitions.hex_82.hex_47.Def_FulfillFlex_IsDLPOptimal
import Definitions.hex_79.hex_a6.Def_FulfillFlex_meanDemand
import Definitions.hex_7d.hex_b7.Def_FulfillFlex_expectedCost

open scoped ENNReal
open FulfillFlex

private lemma expectation_mono {X : Type} (P : PMF X) {g₁ g₂ : X → ℝ≥0∞}
    (h : ∀ x, g₁ x ≤ g₂ x) : expectation P g₁ ≤ expectation P g₂ :=
  ENNReal.tsum_le_tsum fun x => by gcongr; exact h x

private lemma expectation_const {X : Type} (P : PMF X) (C : ℝ≥0∞) :
    expectation P (fun _ => C) = C := by
  unfold expectation
  rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

private lemma expectation_le_const {X : Type} (P : PMF X) {g : X → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ x, g x ≤ C) : expectation P g ≤ C :=
  le_trans (expectation_mono P h) (le_of_eq (expectation_const P C))

private lemma expectation_add {X : Type} (P : PMF X) (g₁ g₂ : X → ℝ≥0∞) :
    expectation P (fun x => g₁ x + g₂ x) = expectation P g₁ + expectation P g₂ := by
  unfold expectation
  simp_rw [mul_add]
  exact ENNReal.tsum_add

private lemma expectation_pure {X : Type} (a : X) (g : X → ℝ≥0∞) :
    expectation (PMF.pure a) g = g a := by
  unfold expectation
  rw [tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x hx; simp [PMF.pure_apply, hx]

private lemma expectation_bind {X Y : Type} (P : PMF X) (Q : X → PMF Y) (g : Y → ℝ≥0∞) :
    expectation (P.bind Q) g = expectation P (fun x => expectation (Q x) g) := by
  unfold expectation
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]
  congr 1
  ext x
  rw [ENNReal.tsum_mul_left]

private lemma expectation_map {X Y : Type} (P : PMF X) (φ : X → Y) (g : Y → ℝ≥0∞) :
    expectation (P.map φ) g = expectation P (fun x => g (φ x)) := by
  classical
  unfold expectation
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  have hmul : ∀ y x, (if y = φ x then P x else 0) * g y = if y = φ x then P x * g y else 0 := by
    intro y x; split_ifs <;> simp
  simp_rw [hmul]
  rw [ENNReal.tsum_comm]
  congr 1
  ext x
  rw [tsum_eq_single (φ x)]
  · simp
  · intro y hy; simp [hy]

private def arrivalsCount {N : ℕ} (j : DC N) (w : List (DC N × Bool)) : ℕ :=
  w.countP (fun a => decide (a.1 = j))

private lemma arrivalsCount_append {N : ℕ} (j : DC N) (w₁ w₂ : List (DC N × Bool)) :
    arrivalsCount j (w₁ ++ w₂) = arrivalsCount j w₁ + arrivalsCount j w₂ := by
  simp [arrivalsCount, List.countP_append]

private lemma expectation_attachCoins_count {N : ℕ} (α : DC N → unitInterval) (j : DC N)
    (l : List (DC N)) :
    expectation (attachCoins α l) (fun w => (arrivalsCount j w : ℝ≥0∞)) = (l.count j : ℝ≥0∞) := by
  induction l with
  | nil =>
    simp [attachCoins, arrivalsCount, expectation_pure]
  | cons k l' ih =>
    simp only [attachCoins]
    rw [expectation_bind]
    have hinner : ∀ b : Bool,
        expectation ((attachCoins α l').map fun w => (k, b) :: w)
          (fun w => (arrivalsCount j w : ℝ≥0∞)) =
        ((if k = j then (1 : ℕ) else 0) : ℝ≥0∞) + (l'.count j : ℝ≥0∞) := by
      intro b
      rw [expectation_map]
      have hstep : ∀ w, (arrivalsCount j ((k, b) :: w) : ℝ≥0∞) =
          ((if k = j then (1 : ℕ) else 0) : ℝ≥0∞) + (arrivalsCount j w : ℝ≥0∞) := by
        intro w
        by_cases hkj : k = j
        · simp [arrivalsCount, hkj, add_comm]
        · simp [arrivalsCount, hkj]
      simp_rw [hstep]
      rw [expectation_add, expectation_const, ih]
    simp_rw [hinner]
    rw [expectation_const]
    by_cases hkj : k = j
    · subst hkj; simp [add_comm]
    · simp [hkj]

private lemma expectation_shuffle_count {N : ℕ} (j : DC N) (l : List (DC N)) :
    expectation (shuffle l) (fun l' => (l'.count j : ℝ≥0∞)) = (l.count j : ℝ≥0∞) := by
  unfold shuffle
  rw [expectation_map]
  have hperm : ∀ σ : Equiv.Perm (Fin l.length),
      (List.ofFn fun i => l.get (σ i)).count j = l.count j := by
    intro σ
    have h1 : (List.ofFn fun i => l.get (σ i)).Perm (List.ofFn fun i => l.get i) :=
      Equiv.Perm.ofFn_comp_perm σ (fun i => l.get i)
    rw [List.ofFn_get] at h1
    exact h1.count_eq j
  simp_rw [hperm]
  exact expectation_const _ _

private lemma count_arrivalsOf {N : ℕ} (d : DC N → ℕ) (j : DC N) :
    (arrivalsOf d).count j = d j := by
  unfold arrivalsOf
  rw [List.count_flatMap]
  have hsum : ((List.finRange (N + 1)).map fun k => (List.replicate (d k) k).count j).sum =
      ∑ k : DC N, (List.replicate (d k) k).count j := by
    rw [← List.sum_toFinset _ (List.nodup_finRange (N + 1))]
    congr 1
    ext k
    simp
  dsimp only [Function.comp_def]
  rw [hsum]
  have hterm : ∀ k : DC N, (List.replicate (d k) k).count j = if k = j then d k else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [List.count_replicate, Ne.symm hkj]
  simp_rw [hterm]
  simp

private lemma expectation_dayLaw_count {N : ℕ} (ν : PMF (DC N → ℕ)) (α : DC N → unitInterval)
    (hν : FiniteMean ν) (j : DC N) :
    expectation (dayLaw ν α) (fun w => (arrivalsCount j w : ℝ≥0∞)) =
      ENNReal.ofReal (meanDemand ν j) := by
  unfold dayLaw
  rw [expectation_bind]
  have hinner : ∀ d : DC N → ℕ,
      expectation ((shuffle (arrivalsOf d)).bind (attachCoins α))
        (fun w => (arrivalsCount j w : ℝ≥0∞)) = (d j : ℝ≥0∞) := by
    intro d
    rw [expectation_bind]
    simp_rw [expectation_attachCoins_count]
    rw [expectation_shuffle_count, count_arrivalsOf]
  simp_rw [hinner]
  unfold expectation meanDemand
  rw [ENNReal.ofReal_toReal (hν j)]

private lemma expectation_horizonLaw_count {N : ℕ} (ν : PMF (DC N → ℕ)) (α : DC N → unitInterval)
    (hν : FiniteMean ν) (T : ℕ) (j : DC N) :
    expectation (horizonLaw ν α T) (fun w => (arrivalsCount j w : ℝ≥0∞)) =
      ENNReal.ofReal ((T : ℝ) * meanDemand ν j) := by
  induction T with
  | zero =>
    simp [horizonLaw, arrivalsCount, expectation_pure]
  | succ T ih =>
    simp only [horizonLaw]
    rw [expectation_bind]
    have hinner : ∀ w : List (DC N × Bool),
        expectation ((dayLaw ν α).map fun w' => w ++ w')
          (fun w'' => (arrivalsCount j w'' : ℝ≥0∞)) =
        (arrivalsCount j w : ℝ≥0∞) + ENNReal.ofReal (meanDemand ν j) := by
      intro w
      rw [expectation_map]
      simp_rw [arrivalsCount_append, Nat.cast_add]
      rw [expectation_add, expectation_const, expectation_dayLaw_count ν α hν j]
    simp_rw [hinner]
    rw [expectation_add, ih, expectation_const]
    have hμ_nn : 0 ≤ meanDemand ν j := ENNReal.toReal_nonneg
    have hT_nn : 0 ≤ (T : ℝ) * meanDemand ν j := mul_nonneg (Nat.cast_nonneg T) hμ_nn
    rw [← ENNReal.ofReal_add hT_nn hμ_nn]
    congr 1
    push_cast
    ring

private lemma step_spill_le {N : ℕ} {A : Set (DC N × DC N)} {c : DC N → DC N → ℝ}
    {θ : DC N → DC N → ℝ} {s : State N} (hs : ∀ u v, (s.spill u v : ℝ) ≤ θ u v)
    (a : DC N × Bool) : ∀ u v, ((step A c θ s a).spill u v : ℝ) ≤ θ u v := by
  intro u v
  unfold step
  split_ifs with h1 h2
  · exact hs u v
  · exact hs u v
  · cases hsrc : lowestCostSource c a.1 (eligible A θ s a.1) with
    | none => exact hs u v
    | some k =>
      have hk_mem : k ∈ eligible A θ s a.1 := by
        unfold lowestCostSource at hsrc
        split_ifs at hsrc with hne
        · injection hsrc with hk
          rw [← hk]
          exact Finset.mem_of_mem_filter _ (Finset.min'_mem _ hne)
      simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
      simp only [State.fillSpill]
      by_cases huk : u = k
      · subst huk
        by_cases hva : v = a.1
        · subst hva
          simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
          exact hk_mem.2.2.2
        · simp only [Function.update_self, Function.update_of_ne hva]
          exact hs u v
      · simp only [Function.update_of_ne huk]
        exact hs u v

private lemma run_spill_le {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (θ : DC N → DC N → ℝ) (r : DC N → ℝ) (hθ : ∀ u v, 0 ≤ θ u v) (w : List (DC N × Bool)) :
    ∀ u v, ((run A c θ r w).spill u v : ℝ) ≤ θ u v := by
  unfold run
  suffices h : ∀ s : State N, (∀ u v, (s.spill u v : ℝ) ≤ θ u v) →
      ∀ u v, ((w.foldl (step A c θ) s).spill u v : ℝ) ≤ θ u v by
    exact h (initState r) (fun u v => by simpa [initState] using hθ u v)
  induction w with
  | nil => intro s hs; exact hs
  | cons a w' ih =>
    intro s hs
    exact ih (step A c θ s a) (step_spill_le hs a)

private lemma step_inv_local {N : ℕ} {A : Set (DC N × DC N)} {c : DC N → DC N → ℝ}
    {θ : DC N → DC N → ℝ} {r : DC N → ℝ} {s : State N}
    (hs : ∀ u, 0 ≤ s.inv u ∧ s.inv u + (s.localFill u : ℝ) ≤ r u) (a : DC N × Bool) :
    ∀ u, 0 ≤ (step A c θ s a).inv u ∧
      (step A c θ s a).inv u + ((step A c θ s a).localFill u : ℝ) ≤ r u := by
  intro u
  unfold step
  split_ifs with h1 h2
  · simp only [State.fillLocal]
    by_cases hua : u = a.1
    · subst hua
      simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith, by linarith [(hs a.1).2]⟩
    · simp only [Function.update_of_ne hua]
      exact hs u
  · exact hs u
  · cases hsrc : lowestCostSource c a.1 (eligible A θ s a.1) with
    | none => exact hs u
    | some k =>
      have hk_mem : k ∈ eligible A θ s a.1 := by
        unfold lowestCostSource at hsrc
        split_ifs at hsrc with hne
        · injection hsrc with hk
          rw [← hk]
          exact Finset.mem_of_mem_filter _ (Finset.min'_mem _ hne)
      simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
      simp only [State.fillSpill]
      by_cases huk : u = k
      · subst huk
        simp only [Function.update_self]
        exact ⟨by linarith [hk_mem.2.2.1], by linarith [(hs u).2]⟩
      · simp only [Function.update_of_ne huk]
        exact hs u

private lemma run_local_le_inv {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (θ : DC N → DC N → ℝ) (r : DC N → ℝ) (hr : ∀ u, 0 ≤ r u) (w : List (DC N × Bool)) (j : DC N) :
    ((run A c θ r w).localFill j : ℝ) ≤ r j := by
  unfold run
  suffices h : ∀ s : State N, (∀ u, 0 ≤ s.inv u ∧ s.inv u + (s.localFill u : ℝ) ≤ r u) →
      ∀ u, 0 ≤ (w.foldl (step A c θ) s).inv u ∧
        (w.foldl (step A c θ) s).inv u + ((w.foldl (step A c θ) s).localFill u : ℝ) ≤ r u by
    have hj := h (initState r) (fun u => by simp [initState, hr u]) j
    linarith
  induction w with
  | nil => intro s hs; exact hs
  | cons a w' ih =>
    intro s hs
    exact ih (step A c θ s a) (step_inv_local hs a)

private lemma run_local_le_arrivals {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (θ : DC N → DC N → ℝ) (r : DC N → ℝ) (w : List (DC N × Bool)) (j : DC N) :
    (run A c θ r w).localFill j ≤ arrivalsCount j w := by
  unfold run
  suffices h : ∀ s : State N,
      (w.foldl (step A c θ) s).localFill j ≤ s.localFill j + arrivalsCount j w by
    simpa [initState] using h (initState r)
  induction w with
  | nil => intro s; simp [arrivalsCount]
  | cons a w' ih =>
    intro s
    have hstep : (step A c θ s a).localFill j ≤
        s.localFill j + if a.1 = j then 1 else 0 := by
      unfold step
      by_cases h1 : 1 ≤ s.inv a.1
      · rw [if_pos h1]
        simp only [State.fillLocal]
        by_cases haj : a.1 = j
        · subst haj; simp
        · simp [Function.update_of_ne (Ne.symm haj)]
      · rw [if_neg h1]
        by_cases h2 : a.2
        · rw [if_pos h2]; change s.localFill j ≤ _; omega
        · rw [if_neg h2]
          cases lowestCostSource c a.1 (eligible A θ s a.1) with
          | none => change s.localFill j ≤ _; omega
          | some k => change s.localFill j ≤ _; omega
    have hcnt : arrivalsCount j (a :: w') = (if a.1 = j then 1 else 0) + arrivalsCount j w' := by
      by_cases haj : a.1 = j <;> simp [arrivalsCount, haj, add_comm]
    rw [List.foldl_cons]
    have hrec := ih (step A c θ s a)
    omega

theorem solution {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (p : DC N → ℝ) (α : DC N → unitInterval) (b : DC N → ℝ) (ν : PMF (DC N → ℕ))
    (hdiag : ∀ j, (j, j) ∈ A) (hA1 : Assumption1 A c p) (hb : ∀ j, 0 ≤ b j)
    (hν : FiniteMean ν) (T : ℕ) (hT : 1 ≤ T) (f : DC N → DC N → ℝ) (l : DC N → ℝ)
    (hf : IsStructuredOptimal A c p α ((T : ℝ) • meanDemand ν) ((T : ℝ) • b) f l) :
    (∀ j, expectedLocal ν α A c f ((T : ℝ) • b) T j ≤ ENNReal.ofReal (f j j)) ∧
      ∀ j' j, j' ≠ j → expectedSpill ν α A c f ((T : ℝ) • b) T j' j ≤ ENNReal.ofReal (f j' j) := by
  have hr : ∀ u, 0 ≤ ((T : ℝ) • b) u := fun u => mul_nonneg (Nat.cast_nonneg T) (hb u)
  constructor
  · intro j
    by_cases hlt : f j j < ((T : ℝ) • meanDemand ν) j
    · have heq : f j j = ((T : ℝ) • b) j := hf.2.2 j hlt
      unfold expectedLocal
      apply expectation_le_const
      intro w
      rw [heq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (run_local_le_inv A c f ((T : ℝ) • b) hr w j)
    · push Not at hlt
      unfold expectedLocal
      have h1 : expectation (horizonLaw ν α T) (fun w => ((run A c f ((T : ℝ) • b) w).localFill j : ℝ≥0∞)) ≤
          expectation (horizonLaw ν α T) (fun w => (arrivalsCount j w : ℝ≥0∞)) :=
        expectation_mono _ fun w => Nat.cast_le.mpr (run_local_le_arrivals A c f ((T : ℝ) • b) w j)
      rw [expectation_horizonLaw_count ν α hν T j] at h1
      exact le_trans h1 (ENNReal.ofReal_le_ofReal hlt)
  · intro j' j _
    unfold expectedSpill
    apply expectation_le_const
    intro w
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (run_spill_le A c f ((T : ℝ) • b) hf.1.1.flow_nonneg w j' j)
