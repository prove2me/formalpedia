-- Prove2me | solution 1 for BeyondLowerQuota.proposition_19_proportional_elimination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:34:16.584638+00:00
-- url     : https://prove2.me/submissions/84e7e0fd-e495-45dd-8c20-887c61ad46c9

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules
open BeyondLowerQuota
set_option linter.unusedSectionVars false
namespace BLQ_P19
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
theorem mem_supp (E : Election V C) {c : C} {i : V} : i ∈ E.supporters c ↔ c ∈ E.A i := by
  simp [Election.supporters]
theorem sat_mono (E : Election V C) {W W' : Finset C} (h : W ⊆ W') (i : V) :
    E.sat W i ≤ E.sat W' i := by
  unfold Election.sat
  exact Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_inter] at hx ⊢; exact ⟨hx.1, h hx.2⟩)
theorem sat_erase_le (E : Election V C) (W : Finset C) (c : C) (i : V) :
    E.sat W i ≤ E.sat (W.erase c) i + 1 := by
  unfold Election.sat
  rw [Finset.inter_erase]
  have := Finset.pred_card_le_card_erase (s := E.A i ∩ W) (a := c)
  omega
theorem sat_erase_of_not_mem (E : Election V C) (W : Finset C) {c : C} {i : V}
    (h : c ∉ E.A i) : E.sat (W.erase c) i = E.sat W i := by
  unfold Election.sat
  rw [Finset.inter_erase, Finset.erase_eq_of_notMem]
  simp [h]
theorem quota_le (E : Election V C) {A B : Finset V} (h : A.card ≤ B.card) :
    E.quota A ≤ E.quota B := by
  unfold Election.quota
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _)
theorem card_lt_of_floor_lt (E : Election V C) {A B : Finset V}
    (h : ⌊E.quota A⌋ < ⌊E.quota B⌋) : A.card < B.card := by
  by_contra hc
  push Not at hc
  have := Int.floor_mono (quota_le E hc)
  omega
theorem uq_part (E : Election V C) (W : Finset C) (hne : ∀ c, ¬ E.IsPEREligible W c) :
    E.UQ W := by
  intro c ⟨hcW, hc⟩
  apply hne c
  refine ⟨hcW, fun i hi => ?_⟩
  have h1 := hc i hi
  have h2 : ⌊E.candQuota c⌋ ≤ ⌈E.candQuota c⌉ := Int.floor_le_ceil _
  omega
theorem jnq_part (E : Election V C) (W : Finset C) (hne : ∀ c, ¬ E.IsPEREligible W c) :
    E.JNQ W := by
  intro c d N' ⟨hcW, _, _, _, hc, _⟩
  apply hne c
  refine ⟨hcW, fun i hi => ?_⟩
  have h1 := hc i hi
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (if d ∉ E.A i then 1 else 0) := by
    split_ifs <;> norm_num
  have h3 : E.candQuota c < (E.sat W i : ℝ) := by linarith
  have h4 : (⌊E.candQuota c⌋ : ℝ) ≤ E.candQuota c := Int.floor_le _
  have h5 : ((⌊E.candQuota c⌋ : ℤ) : ℝ) < ((E.sat W i : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast h5
theorem ejr_part (E : Election V C) (W : Finset C) (hW : E.PEROutcome W) : E.EJRPlus W := by
  classical
  obtain ⟨W₀, ⟨Gs, r', hG0, hGstep, hGejr, hW₀⟩, Ws, r, hWs0, hstep, _, rfl⟩ := hW
  intro d N' hviol
  have hex : ∃ j, E.IsEJRViolation (Ws j) d N' := ⟨r, hviol⟩
  obtain ⟨j0, hP, hle, hmin⟩ : ∃ j0, E.IsEJRViolation (Ws j0) d N' ∧ j0 ≤ r ∧
      ∀ j < j0, ¬ E.IsEJRViolation (Ws j) d N' :=
    ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex hviol, fun j hj => Nat.find_min hex hj⟩
  have hsub1 : ∀ y < r, Ws (y + 1) ⊆ Ws y := by
    intro y hy
    obtain ⟨c, _, _, h⟩ := hstep y hy
    rw [h]; exact Finset.erase_subset _ _
  have hdec : ∀ b, b ≤ r → ∀ a ≤ b, Ws b ⊆ Ws a := by
    intro b
    induction b with
    | zero => intro _ a ha; rw [Nat.le_zero.1 ha]
    | succ b ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact (hsub1 b (by omega)).trans (ih (by omega) a (by omega))
      · rw [show a = b + 1 by omega]
  cases j0 with
  | zero =>
    rw [hWs0, hW₀] at hP
    exact hGejr d N' hP
  | succ j =>
    have hjr : j < r := by omega
    have hnot := hmin j (Nat.lt_succ_self j)
    obtain ⟨cs, hcel, hcmin, hWj1⟩ := hstep j hjr
    obtain ⟨hdnot, hN'sub, hN'ne, hlt⟩ := hP
    have h3 : ⌊E.quota N'⌋ ≤ ⌊E.candQuota d⌋ :=
      Int.floor_mono (quota_le E (Finset.card_le_card hN'sub))
    by_cases hdc : d = cs
    · subst hdc
      obtain ⟨i, hi⟩ := hN'ne
      have hiA : d ∈ E.A i := (mem_supp E).1 (hN'sub hi)
      have h1 := hcel.2 i ((mem_supp E).2 hiA)
      have h2 := sat_erase_le E (Ws j) d i
      have h4 := hlt i hi
      rw [hWj1] at h4
      omega
    · have hdj : d ∉ Ws j := by
        intro h; apply hdnot; rw [hWj1]; exact Finset.mem_erase.2 ⟨hdc, h⟩
      have : ∃ i ∈ N', ⌊E.quota N'⌋ ≤ (E.sat (Ws j) i : ℤ) := by
        by_contra hc
        push Not at hc
        exact hnot ⟨hdj, hN'sub, hN'ne, hc⟩
      obtain ⟨i, hi, hge⟩ := this
      have hlt' := hlt i hi
      rw [hWj1] at hlt'
      have hiA : cs ∈ E.A i := by
        by_contra hc
        rw [sat_erase_of_not_mem E _ hc] at hlt'
        omega
      have h1 := hcel.2 i ((mem_supp E).2 hiA)
      have h2 := sat_erase_le E (Ws j) cs i
      have hfl : ⌊E.candQuota cs⌋ < ⌊E.quota N'⌋ := by omega
      have hs : (E.supporters cs).card < N'.card := card_lt_of_floor_lt E hfl
      have hNd : N'.card ≤ (E.supporters d).card := Finset.card_le_card hN'sub
      have hkeep : ∀ e, (E.supporters cs).card < (E.supporters e).card → e ∈ Ws 0 →
          ∀ y ≤ j + 1, e ∈ Ws y := by
        intro e he he0 y
        induction y with
        | zero => intro _; exact he0
        | succ y ih =>
          intro hy
          have hey := ih (by omega)
          obtain ⟨cy, hcyel, hcymin, hWy⟩ := hstep y (by omega)
          have hcsy : E.IsPEREligible (Ws y) cs := by
            have hsubjy : Ws j ⊆ Ws y := hdec j (by omega) y (by omega)
            refine ⟨hsubjy hcel.1, fun i hi => lt_of_lt_of_le (hcel.2 i hi) ?_⟩
            exact_mod_cast sat_mono E hsubjy i
          have hle' := hcymin cs hcsy
          rw [hWy]
          refine Finset.mem_erase.2 ⟨?_, hey⟩
          intro hec; subst hec; omega
      by_cases hd0 : d ∈ Ws 0
      · exact hdnot (hkeep d (hs.trans_le hNd) hd0 (j + 1) le_rfl)
      · 
        set s := (E.supporters cs).card with hsdef
        have hGsub1 : ∀ t < r', Gs t ⊆ Gs (t + 1) := by
          intro t ht
          obtain ⟨d', N'', _, _, h⟩ := hGstep t ht
          rw [h]; exact Finset.subset_insert _ _
        have hGmono : ∀ b, b ≤ r' → ∀ a ≤ b, Gs a ⊆ Gs b := by
          intro b
          induction b with
          | zero => intro _ a ha; rw [Nat.le_zero.1 ha]
          | succ b ih =>
            intro hb a ha
            rcases Nat.lt_or_ge a (b + 1) with h | h
            · exact (ih (by omega) a (by omega)).trans (hGsub1 b (by omega))
            · rw [show a = b + 1 by omega]
        have hRex : ∃ t, ∀ d' N'', E.IsEJRViolation (Gs t) d' N'' → N''.card ≤ s :=
          ⟨r', fun d' N'' hv => absurd hv (hGejr d' N'')⟩
        obtain ⟨t, hRt, htle, htmin⟩ : ∃ t, (∀ d' N'', E.IsEJRViolation (Gs t) d' N'' →
            N''.card ≤ s) ∧ t ≤ r' ∧ ∀ t' < t, ¬ ∀ d' N'', E.IsEJRViolation (Gs t') d' N'' →
            N''.card ≤ s :=
          ⟨Nat.find hRex, Nat.find_spec hRex,
            Nat.find_min' hRex (fun d' N'' hv => absurd hv (hGejr d' N'')),
            fun t' ht' => Nat.find_min hRex ht'⟩
        have hbig : ∀ t' ≤ t, ∀ e ∈ Gs t', s < (E.supporters e).card := by
          intro t'
          induction t' with
          | zero => intro _ e he; rw [hG0] at he; simp at he
          | succ t' ih =>
            intro ht' e he
            obtain ⟨d', N'', hv, hmax, heq⟩ := hGstep t' (by omega)
            have hnR := htmin t' (by omega)
            push Not at hnR
            obtain ⟨d2, N2, hv2, hgt⟩ := hnR
            have hm := hmax d2 N2 hv2
            rw [heq, Finset.mem_insert] at he
            rcases he with rfl | he
            · exact lt_of_lt_of_le (by omega) (Finset.card_le_card hv.2.1)
            · exact ih (by omega) e he
        have hGW : Gs t ⊆ Ws 0 := by
          rw [hWs0, hW₀]; exact hGmono r' le_rfl t htle
        have hGWj : Gs t ⊆ Ws (j + 1) := fun e he =>
          hkeep e (hbig t le_rfl e he) (hGW he) (j + 1) le_rfl
        have hv : E.IsEJRViolation (Gs t) d N' := by
          refine ⟨fun h => hd0 (hGW h), hN'sub, hN'ne, fun i hi => ?_⟩
          have := hlt i hi
          have hm : E.sat (Gs t) i ≤ E.sat (Ws (j + 1)) i := sat_mono E hGWj i
          omega
        have := hRt d N' hv
        omega
end BLQ_P19
open BLQ_P19
theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C)
    (hW : E.PEROutcome W) : E.UQ W ∧ E.JNQ W ∧ E.EJRPlus W := by
  have hne : ∀ c, ¬ E.IsPEREligible W c := by
    obtain ⟨W₀, _, Ws, r, _, _, hne, rfl⟩ := hW
    exact hne
  exact ⟨uq_part E W hne, jnq_part E W hne, ejr_part E W hW⟩
