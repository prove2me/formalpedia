-- Prove2me | solution 1 for SignOpNorm.thm1_main
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T18:37:55.696591+00:00
-- url     : https://prove2.me/submissions/37c5d14f-b256-4e84-8e32-06a08db6c2c6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_79.hex_02.Thm_SignOpNorm_thm1_case_k0
import Theorems.hex_e0.hex_56.Thm_SignOpNorm_thm1_case_k1
import Theorems.hex_64.hex_66.Thm_SignOpNorm_thm1_case_k_ge_two
open SignOpNorm

theorem solution (k : ℕ) :
    -- (U)
    (∀ f : ℝ → ℝ, IsCk k f → |J f| ≤ Mk k * normCk k f) ∧
    -- (L)
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk k f ∧ (∃ x ∈ I, f x ≠ 0) ∧
      (Mk k - ε) * normCk k f ≤ |J f|) ∧
    -- (E), k ∈ {0, 1}
    (k ≤ 1 → ∀ f : ℝ → ℝ, IsCk k f → (∃ x ∈ I, f x ≠ 0) → |J f| ≠ Mk k * normCk k f) ∧
    -- (E), k ≥ 2
    (2 ≤ k → ∀ f : ℝ → ℝ, IsCk k f → (∃ x ∈ I, f x ≠ 0) →
      (|J f| = 1 / 2 * normCk k f ↔ ∃ t : ℝ, t ≠ 0 ∧ ∀ x ∈ I, f x = t * x)) ∧
    -- ‖J‖_k = M_k
    IsLUB (quotientSet k) (Mk k) ∧
    -- the supremum is attained iff k ≥ 2
    ((∃ f : ℝ → ℝ, IsCk k f ∧ (∃ x ∈ I, f x ≠ 0) ∧ |J f| = Mk k * normCk k f) ↔ 2 ≤ k) := by
  -- The constant of the case k = 1: `M = c₀² = (√3 - 1)² = 4 - 2√3 = M₁`.
  have hM : M = 4 - 2 * Real.sqrt 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold M c0
    rw [show (Real.sqrt 3 - 1) ^ 2 = Real.sqrt 3 ^ 2 - 2 * Real.sqrt 3 + 1 by ring, h3]
    ring
  -- A function in `C^k(I)` that is not identically zero on `I` has positive norm `N_k(f)`.
  have hN : ∀ (n : ℕ) (f : ℝ → ℝ), IsCk n f → (∃ x ∈ I, f x ≠ 0) → 0 < normCk n f := by
    intro n f hf ⟨x, hx, hfx⟩
    have hcont : ContinuousOn f I := (show ContDiffOn ℝ (n : WithTop ℕ∞) f I from hf).continuousOn
    have hnn : ∀ j, 0 ≤ supNormDeriv j f := by
      intro j
      apply Real.sSup_nonneg
      rintro y ⟨z, _, rfl⟩
      exact abs_nonneg _
    have hfun : (fun y => |iderivI 0 f y|) = fun y => |f y| := by
      funext y
      simp [iderivI, iteratedDerivWithin_zero]
    have hbdd : BddAbove ((fun y => |iderivI 0 f y|) '' I) := by
      rw [hfun]
      exact (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
    have h0 : |f x| ≤ supNormDeriv 0 f := by
      unfold supNormDeriv
      apply le_csSup hbdd
      exact ⟨x, hx, by simp [iderivI, iteratedDerivWithin_zero]⟩
    have hsum : supNormDeriv 0 f ≤ normCk n f := by
      unfold normCk
      exact Finset.single_le_sum (f := fun j => supNormDeriv j f) (fun j _ => hnn j)
        (Finset.mem_range.mpr (Nat.succ_pos n))
    have hpos : 0 < |f x| := abs_pos.mpr hfx
    linarith
  -- (U), (L), (E): one case milestone per regime of `k`.
  have hULE :
      (∀ f : ℝ → ℝ, IsCk k f → |J f| ≤ Mk k * normCk k f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk k f ∧ (∃ x ∈ I, f x ≠ 0) ∧
        (Mk k - ε) * normCk k f ≤ |J f|) ∧
      (k ≤ 1 → ∀ f : ℝ → ℝ, IsCk k f → (∃ x ∈ I, f x ≠ 0) → |J f| ≠ Mk k * normCk k f) ∧
      (2 ≤ k → ∀ f : ℝ → ℝ, IsCk k f → (∃ x ∈ I, f x ≠ 0) →
        (|J f| = 1 / 2 * normCk k f ↔ ∃ t : ℝ, t ≠ 0 ∧ ∀ x ∈ I, f x = t * x)) := by
    obtain h | h | h : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    · subst h
      obtain ⟨hU, hL, hE⟩ := thm1_case_k0
      have e0 : Mk 0 = 2 := rfl
      rw [e0]
      exact ⟨hU, hL, fun _ => hE, fun h => absurd h (by norm_num)⟩
    · subst h
      obtain ⟨hU, hL, hE⟩ := thm1_case_k1
      have e1 : Mk 1 = M := by rw [hM]; rfl
      rw [e1]
      exact ⟨hU, hL, fun _ => hE, fun h => absurd h (by norm_num)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      obtain ⟨hU, hL, hE⟩ := thm1_case_k_ge_two (m + 2) h
      have e2 : Mk (m + 2) = 1 / 2 := rfl
      rw [e2]
      exact ⟨hU, hL, fun h' => absurd h' (by omega), fun _ => hE⟩
  obtain ⟨hU, hL, hE1, hE2⟩ := hULE
  refine ⟨hU, hL, hE1, hE2, ?_, ?_⟩
  · -- `M_k` is the least upper bound of the quotients `|J f| / N_k(f)`.
    constructor
    · rintro q ⟨f, hf, hnz, rfl⟩
      rw [div_le_iff₀ (hN k f hf hnz)]
      exact hU f hf
    · intro B hB
      apply le_of_forall_sub_le
      intro ε hε
      obtain ⟨f, hf, hnz, hfL⟩ := hL ε hε
      have hq : |J f| / normCk k f ∈ quotientSet k := ⟨f, hf, hnz, rfl⟩
      calc Mk k - ε ≤ |J f| / normCk k f := by
            rw [le_div_iff₀ (hN k f hf hnz)]
            exact hfL
        _ ≤ B := hB hq
  · -- Attainment happens exactly when `k ≥ 2`.
    constructor
    · rintro ⟨f, hf, hnz, heq⟩
      by_contra hk
      exact hE1 (by omega) f hf hnz heq
    · intro hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hid : IsCk (m + 2) (fun x : ℝ => x) := contDiffOn_id
      have hnz : ∃ x ∈ I, (fun x : ℝ => x) x ≠ 0 :=
        ⟨1, ⟨by norm_num, by norm_num⟩, one_ne_zero⟩
      have hatt := (hE2 hk (fun x : ℝ => x) hid hnz).mpr
        ⟨1, one_ne_zero, fun x _ => (one_mul x).symm⟩
      have e2 : Mk (m + 2) = 1 / 2 := rfl
      exact ⟨fun x : ℝ => x, hid, hnz, by rw [e2]; exact hatt⟩
