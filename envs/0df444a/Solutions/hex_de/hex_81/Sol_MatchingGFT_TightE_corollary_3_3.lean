-- Prove2me | solution 1 for MatchingGFT.TightE.corollary_3_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:03:30.165312+00:00
-- url     : https://prove2.me/submissions/05376f5c-8da5-444b-bcb3-82df373259a2

import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market

open MatchingGFT.TightE

private theorem firstBest_spec {B S : Type*} {m : Market B S}
    (hm : m.IsValid) (rank : Finset (B × S) → ℕ) (t : Profile B S) :
    let M := firstBest m rank t
    M ∈ m.family ∧ (∀ N ∈ m.family, gft N t ≤ gft M t) ∧
      ∀ N ∈ m.family, gft N t = gft M t → rank M ≤ rank N := by
  classical
  let score (M : Finset (B × S)) : EReal := gft M t
  obtain ⟨A, hA, hmax⟩ := m.family.exists_max_image score hm.family_nonempty
  let tied := m.family.filter (fun M => score M = score A)
  have hA_tied : A ∈ tied := Finset.mem_filter.mpr ⟨hA, rfl⟩
  obtain ⟨K, hK, hmin⟩ := tied.exists_min_image rank ⟨A, hA_tied⟩
  have hk := Finset.mem_filter.mp hK
  have hex : ∃ M, M ∈ m.family ∧ (∀ N ∈ m.family, score N ≤ score M) ∧
      ∀ N ∈ m.family, score N = score M → rank M ≤ rank N := by
    refine ⟨K, hk.1, ?_, ?_⟩
    · intro N hN
      rw [hk.2]
      exact hmax N hN
    · intro N hN hscore
      exact hmin N (Finset.mem_filter.mpr ⟨hN, hscore.trans hk.2⟩)
  have hbest := Classical.epsilon_spec hex
  refine ⟨hbest.1, ?_, ?_⟩
  · intro N hN
    exact EReal.coe_le_coe_iff.mp (hbest.2.1 N hN)
  · intro N hN hscore
    exact hbest.2.2 N hN (congrArg Real.toEReal hscore)

private theorem firstBest_eq_of_equal_gap {B S : Type*} {m : Market B S}
    (hm : m.IsValid) {rank : Finset (B × S) → ℕ} (hrank : IsTieOrder m rank)
    {t u : Profile B S}
    (hgap : gft (firstBest m rank t) t - gft (firstBest m rank u) t =
      gft (firstBest m rank t) u - gft (firstBest m rank u) u) :
    firstBest m rank t = firstBest m rank u := by
  let M := firstBest m rank t
  let N := firstBest m rank u
  change gft M t - gft N t = gft M u - gft N u at hgap
  obtain ⟨hM, hMmax, hMrank⟩ := firstBest_spec hm rank t
  obtain ⟨hN, hNmax, hNrank⟩ := firstBest_spec hm rank u
  have h₁ : gft N t ≤ gft M t := hMmax N hN
  have h₂ : gft M u ≤ gft N u := hNmax M hM
  have ht : gft N t = gft M t := by linarith only [h₁, h₂, hgap]
  have hu : gft M u = gft N u := by linarith only [h₁, h₂, hgap]
  exact hrank hM hN (le_antisymm (hMrank N hN ht) (hNrank M hM hu))

private theorem gft_shift_of_edge {B S : Type*} [DecidableEq B] [DecidableEq S]
    {M : Finset (B × S)} {e : B × S} (he : e ∈ M) (t u : Profile B S) (δ : ℝ)
    (hon : u.1 e.1 - u.2 e.2 = (t.1 e.1 - t.2 e.2) + δ)
    (hoff : ∀ a ∈ M, a ≠ e → u.1 a.1 - u.2 a.2 = t.1 a.1 - t.2 a.2) :
    gft M u = gft M t + δ := by
  have hsum : (∑ a ∈ M.erase e, (u.1 a.1 - u.2 a.2)) =
      ∑ a ∈ M.erase e, (t.1 a.1 - t.2 a.2) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    exact hoff a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
  unfold gft
  rw [← Finset.sum_erase_add _ _ he, ← Finset.sum_erase_add _ _ he, hsum, hon, add_assoc]

private theorem gft_updateBuyer_of_mem {B S : Type*} [DecidableEq B] [DecidableEq S]
    {E M : Finset (B × S)} (hM : IsMatching E M) {i : B} {j : S} (he : (i, j) ∈ M)
    (t : Profile B S) (x : ℝ) : gft M (updateBuyer t i x) = gft M t + (x - t.1 i) := by
  refine gft_shift_of_edge he t (updateBuyer t i x) (x - t.1 i) ?_ ?_
  · simp [updateBuyer]
  · intro a ha hne
    have hi : a.1 ≠ i := fun h => hne (hM.2 a ha (i, j) he (Or.inl h))
    simp [updateBuyer, Function.update_of_ne hi]

private theorem gft_updateSeller_of_mem {B S : Type*} [DecidableEq B] [DecidableEq S]
    {E M : Finset (B × S)} (hM : IsMatching E M) {i : B} {j : S} (he : (i, j) ∈ M)
    (t : Profile B S) (x : ℝ) : gft M (updateSeller t j x) = gft M t + (t.2 j - x) := by
  refine gft_shift_of_edge he t (updateSeller t j x) (t.2 j - x) ?_ ?_
  · simp [updateSeller]
  · intro a ha hne
    have hj : a.2 ≠ j := fun h => hne (hM.2 a ha (i, j) he (Or.inr h))
    simp [updateSeller, Function.update_of_ne hj]

/-- A buyer or seller who is matched at both reports has the same partner at both. -/
theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ) (hrank : IsTieOrder m rank) :
    (∀ t : Profile B S, IsNonnegProfile t → ∀ (i : B) (x x' : ℝ) (j j' : S), 0 ≤ x → 0 ≤ x' →
      (i, j) ∈ firstBest m rank (updateBuyer t i x) →
      (i, j') ∈ firstBest m rank (updateBuyer t i x') → j = j') ∧
    (∀ t : Profile B S, IsNonnegProfile t → ∀ (j : S) (x x' : ℝ) (i i' : B), 0 ≤ x → 0 ≤ x' →
      (i, j) ∈ firstBest m rank (updateSeller t j x) →
      (i', j) ∈ firstBest m rank (updateSeller t j x') → i = i') := by
  constructor
  · intro t _ i x x' j j' _ _ he he'
    have hM := hm.family_matching _ (firstBest_spec hm rank (updateBuyer t i x)).1
    have hN := hm.family_matching _ (firstBest_spec hm rank (updateBuyer t i x')).1
    have hsame : firstBest m rank (updateBuyer t i x) = firstBest m rank (updateBuyer t i x') := by
      apply firstBest_eq_of_equal_gap hm hrank
      rw [gft_updateBuyer_of_mem hM he, gft_updateBuyer_of_mem hN he',
        gft_updateBuyer_of_mem hM he, gft_updateBuyer_of_mem hN he']
      ring
    rw [← hsame] at he'
    exact congrArg Prod.snd (hM.2 (i, j) he (i, j') he' (Or.inl rfl))
  · intro t _ j x x' i i' _ _ he he'
    have hM := hm.family_matching _ (firstBest_spec hm rank (updateSeller t j x)).1
    have hN := hm.family_matching _ (firstBest_spec hm rank (updateSeller t j x')).1
    have hsame : firstBest m rank (updateSeller t j x) = firstBest m rank (updateSeller t j x') := by
      apply firstBest_eq_of_equal_gap hm hrank
      rw [gft_updateSeller_of_mem hM he, gft_updateSeller_of_mem hN he',
        gft_updateSeller_of_mem hM he, gft_updateSeller_of_mem hN he']
      ring
    rw [← hsame] at he'
    exact congrArg Prod.fst (hM.2 (i, j) he (i', j) he' (Or.inr rfl))
