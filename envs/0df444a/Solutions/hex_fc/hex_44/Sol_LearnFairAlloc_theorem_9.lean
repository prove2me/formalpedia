-- Prove2me | solution 1 for LearnFairAlloc.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:35:36.000506+00:00
-- url     : https://prove2.me/submissions/bf8e037b-2852-44c9-bced-05ff63bfb55c

import Theorems.hex_cd.hex_cd.Thm_LearnFairAlloc_theorem_3
import Definitions.hex_13.hex_b4.Def_LearnFairAlloc_Feedback

namespace LearnFairAlloc.T9

open LearnFairAlloc

theorem envy_transfer {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (A A' : Fin n → Finset (Fin m))
    (i j : Fin n) (h : EF1Envies v A i j) (hi : A' i = A i) (hj : A' j = A j) :
    EF1Envies v A' i j := by
  unfold EF1Envies at *
  rw [hi, hj]; exact h

theorem consistent_of_truthful {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (As : Fin n → Finset (Fin m)) (hE : IsEF1 v As) (Bl : Set (BlTuple n m))
    (htr : ∀ τ ∈ Bl, ∃ (A : Fin n → Finset (Fin m)) (j : Fin n),
      EF1Envies v A τ.1 j ∧ A τ.1 = τ.2.1 ∧ A j = τ.2.2) :
    ConsistentWith As Bl := by
  intro τ hτ
  by_contra hc
  simp only [not_or, not_not, not_forall] at hc
  obtain ⟨h1, j, hj, h2⟩ := hc
  obtain ⟨A, j', hen, hA1, hA2⟩ := htr τ hτ
  have : EF1Envies v As τ.1 j := by
    unfold EF1Envies at hen ⊢; rw [h1, h2, ← hA1, ← hA2]; exact hen
  exact hE _ _ this

/-- Representation of almost-contiguous bundles by a finite type. -/
def rep (m : ℕ) (p : Option (Fin m × Fin m) × Option (Fin m)) : Finset (Fin m) :=
  (match p.1 with
    | none => ∅
    | some ab => itv m (ab.1.val : ℤ) (ab.2.val : ℤ)) ∪ p.2.toFinset

theorem ac_mem_image {m : ℕ} (S : Finset (Fin m)) (hS : IsAlmostContiguousBundle S) :
    S ∈ Finset.univ.image (rep m) := by
  obtain ⟨L, R, hsub, hcard⟩ := hS
  rw [Finset.mem_image]
  -- interval part
  have hI : ∃ o : Option (Fin m × Fin m), (match o with
      | none => (∅ : Finset (Fin m))
      | some ab => itv m (ab.1.val : ℤ) (ab.2.val : ℤ)) = itv m L R := by
    by_cases hne : (itv m L R).Nonempty
    · have hmem : ∀ (a b : ℤ) (x : Fin m), x ∈ itv m a b ↔ a ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ b := by
        intro a b x; simp [itv]
      obtain ⟨lo, hlo⟩ : ∃ lo, lo = (itv m L R).min' hne := ⟨_, rfl⟩
      obtain ⟨hi, hhi⟩ : ∃ hi, hi = (itv m L R).max' hne := ⟨_, rfl⟩
      have hmin : lo ∈ itv m L R := hlo ▸ Finset.min'_mem _ hne
      have hmax : hi ∈ itv m L R := hhi ▸ Finset.max'_mem _ hne
      refine ⟨some (lo, hi), ?_⟩
      ext x
      show x ∈ itv m lo hi ↔ x ∈ itv m L R
      rw [hmem, hmem]
      rw [hmem] at hmin hmax
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · linarith [hmin.1]
        · linarith [hmax.2]
      · rintro ⟨h1, h2⟩
        have hx : x ∈ itv m L R := (hmem _ _ _).2 ⟨h1, h2⟩
        have a1 := Finset.min'_le _ x hx
        have a2 := Finset.le_max' _ x hx
        rw [← hlo] at a1; rw [← hhi] at a2
        constructor
        · exact_mod_cast a1
        · exact_mod_cast a2
    · refine ⟨none, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  obtain ⟨o, ho⟩ := hI
  have hS' : S = itv m L R ∪ (S \ itv m L R) := (Finset.union_sdiff_of_subset hsub).symm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · refine ⟨(o, none), Finset.mem_univ _, ?_⟩
    rw [Finset.card_eq_zero] at h0
    simp only [rep, Option.toFinset_none, Finset.union_empty]
    rw [ho, hS', h0, Finset.union_empty]
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    refine ⟨(o, some e), Finset.mem_univ _, ?_⟩
    simp only [rep, Option.toFinset_some]
    rw [ho, hS', he]

theorem card_image_rep_le (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.image (rep m)).card ≤ 4 * m ^ 3 := by
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  nlinarith [hm, Nat.mul_le_mul hm hm]

theorem partial_run_bound {n m : ℕ} (hm : 1 ≤ m) (v : Fin n → Finset (Fin m) → ℝ) (L : ℕ)
    (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n)
    (hrun : IsAlg6PartialRun v L A w) : L ≤ 17 * n * m ^ 6 := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; exact Nat.zero_le _
  set U := Finset.univ.image (rep m) with hU
  let τ : ℕ → BlTuple n m := fun t => ((w t).1, A t (w t).1, A t (w t).2)
  have hinj : Set.InjOn τ (Finset.range (L - 1) : Set ℕ) := by
    intro s hs t ht hst
    simp only [Finset.coe_range, Set.mem_Iio] at hs ht
    by_contra hne
    -- wlog s < t
    have key : ∀ a b, a < b → b < L - 1 → τ a = τ b → False := by
      intro a b hab hb heq
      have hadm := (hrun b (by omega)).1
      have henv := (hrun b (by omega)).2 (by omega)
      have hmem : τ a ∈ blacklistBefore A w b := ⟨a, hab, rfl⟩
      rcases hadm.2.2 (τ a) hmem with h | h
      · apply h; rw [heq]
      · have hneq : (w b).2 ≠ (w b).1 := by
          intro h'
          have := henv.1; rw [h'] at this; exact lt_irrefl _ this
        apply h (w b).2 (by rw [heq]; exact hneq)
        rw [heq]
    rcases lt_or_gt_of_ne hne with h | h
    · exact key s t h ht hst
    · exact key t s h hs hst.symm
  have hsub : (Finset.range (L - 1)).image τ ⊆ (Finset.univ : Finset (Fin n)) ×ˢ U ×ˢ U := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at ht
    have hadm := (hrun t (by omega)).1
    simp only [Finset.mem_product, Finset.mem_univ, true_and, τ]
    exact ⟨ac_mem_image _ (hadm.2.1 _), ac_mem_image _ (hadm.2.1 _)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_product,
    Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
  have hU4 := card_image_rep_le m hm
  have h1 : n * (U.card * U.card) ≤ n * (4 * m ^ 3 * (4 * m ^ 3)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hU4 hU4)
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd (w 0).1.isLt (by omega)
    · exact h
  have hm6 : 1 ≤ m ^ 6 := Nat.one_le_pow _ _ hm
  have : 4 * m ^ 3 * (4 * m ^ 3) = 16 * m ^ 6 := by ring
  rw [this] at h1
  have h2 : 1 ≤ n * m ^ 6 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e1 : n * (16 * m ^ 6) = 16 * (n * m ^ 6) := by ring
  have e2 : 17 * n * m ^ 6 = 17 * (n * m ^ 6) := by ring
  rw [e1] at h1; rw [e2]; omega

end LearnFairAlloc.T9

open LearnFairAlloc LearnFairAlloc.T9

theorem solution :
    ∃ C : ℕ, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∀ v : Fin n → Finset (Fin m) → ℝ, (∀ i, IsMonotoneGoodsValuation (v i)) →
        (∀ (L : ℕ) (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n),
            IsAlg6PartialRun v L A w →
            (0 < L → EF1Envies v (A (L - 1)) (w (L - 1)).1 (w (L - 1)).2) →
            ∃ A' : Fin n → Finset (Fin m), IsAdmissible A' (blacklistBefore A w L)) ∧
        (∀ (L : ℕ) (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n),
            IsAlg6PartialRun v L A w → L ≤ C * n * m ^ 6) ∧
        (∀ (L : ℕ) (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n),
            IsAlg6TerminalRun v L A w →
              IsAlmostContiguous (A (L - 1)) ∧ IsEF1 v (A (L - 1))) := by
  refine ⟨17, fun n m hn hm v hv => ?_⟩
  obtain ⟨As, hAl, hAC, hEF⟩ := theorem_3 n m (by omega) v hv
  refine ⟨?_, ?_, ?_⟩
  · intro L A w hrun hlast
    refine ⟨As, hAl, hAC, consistent_of_truthful v As hEF _ ?_⟩
    rintro τ ⟨s, hs, rfl⟩
    refine ⟨A s, (w s).2, ?_, rfl, rfl⟩
    by_cases h : s + 1 < L
    · exact (hrun s hs).2 h
    · have : s = L - 1 := by omega
      subst this; exact hlast (by omega)
  · intro L A w hrun
    exact partial_run_bound hm v L A w hrun
  · rintro L A w ⟨hL, hrun, hterm⟩
    refine ⟨(hrun (L - 1) (by omega)).1.2.1, ?_⟩
    intro i j henv
    apply hterm
    refine ⟨i, j, henv, As, hAl, hAC, consistent_of_truthful v As hEF _ ?_⟩
    intro τ hτ
    rcases hτ with rfl | ⟨s, hs, rfl⟩
    · exact ⟨A (L - 1), j, henv, rfl, rfl⟩
    · exact ⟨A s, (w s).2, (hrun s (by omega)).2 (by omega), rfl, rfl⟩
