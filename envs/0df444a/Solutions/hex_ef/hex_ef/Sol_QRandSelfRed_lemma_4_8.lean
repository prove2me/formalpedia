-- Prove2me | solution 1 for QRandSelfRed.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:39:12.51735+00:00
-- url     : https://prove2.me/submissions/566cc0ae-fb50-467c-988e-a9c180dda4d4

import Definitions.hex_79.hex_74.Def_QRandSelfRed_Extract

open Matrix
open QRandSelfRed

namespace P2M_efef41eb

variable {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n : ℕ}

lemma rowVal_eq (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) (r : Fin n) :
    rowVal M v r = (M *ᵥ v) r := by
  unfold rowVal supp
  rw [Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j = 0
  · simp [h]
  · simp [h]

lemma firstDiff_none {y y' : Fin n → 𝔽} (h : firstDiff y y' = none) : y = y' := by
  unfold firstDiff at h
  rw [List.find?_eq_none] at h
  funext r
  have := h r (List.mem_finRange r)
  simpa using this

lemma firstDiff_some {y y' : Fin n → 𝔽} {r : Fin n} (h : firstDiff y y' = some r) :
    y r ≠ y' r := by
  unfold firstDiff at h
  have := List.find?_some h
  simpa using this

lemma selectStep_left (M : Matrix (Fin n) (Fin n) 𝔽) (v y : Fin n → 𝔽) :
    selectStep M v (M *ᵥ v) y = M *ᵥ v := by
  unfold selectStep
  split
  · rfl
  · rename_i r _
    rw [rowVal_eq]
    simp

lemma selectStep_right (M : Matrix (Fin n) (Fin n) 𝔽) (v ystar : Fin n → 𝔽) :
    selectStep M v ystar (M *ᵥ v) = M *ᵥ v := by
  unfold selectStep
  split
  · rename_i h
    exact (firstDiff_none h).symm
  · rename_i r h
    have hr := firstDiff_some h
    rw [rowVal_eq]
    rw [if_neg (fun h' => hr h'.symm)]

lemma foldl_select (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) :
    ∀ (ys : List (Fin n → 𝔽)) (y : Fin n → 𝔽), (y = M *ᵥ v ∨ M *ᵥ v ∈ ys) →
      ys.foldl (selectStep M v) y = M *ᵥ v := by
  intro ys
  induction ys with
  | nil =>
    intro y h
    rcases h with h | h
    · simpa using h
    · simp at h
  | cons z zs ih =>
    intro y h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · left
      rw [h, selectStep_left]
    · rcases List.mem_cons.1 h with h' | h'
      · left
        rw [← h', selectStep_right]
      · right
        exact h'

lemma select_eq_of_mem (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽)
    (l : List (Fin n → 𝔽)) (h : M *ᵥ v ∈ l) : select M v l = M *ᵥ v := by
  cases l with
  | nil => simp at h
  | cons y ys =>
    unfold select
    apply foldl_select
    rcases List.mem_cons.1 h with h' | h'
    · left; exact h'.symm
    · right; exact h'

/-- The rank of a coordinate among the support coordinates. -/
def rk (v : Fin n → 𝔽) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun j' : Fin n => j' < j ∧ v j' ≠ 0)).card

lemma rk_strictMono (v : Fin n → 𝔽) {j1 j2 : Fin n} (hj1 : v j1 ≠ 0) (h : j1 < j2) :
    rk v j1 < rk v j2 := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j1, ?_, ?_⟩
    · simp [h, hj1]
    · simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨lt_trans hx.1 h, hx.2⟩

lemma rk_injOn (v : Fin n → 𝔽) : Set.InjOn (rk v) (supp v : Set (Fin n)) := by
  intro j1 hj1 j2 hj2 h
  simp only [supp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj1 hj2
  rcases lt_trichotomy j1 j2 with h' | h' | h'
  · exact absurd h (ne_of_lt (rk_strictMono v hj1 h'))
  · exact h'
  · exact absurd h (ne_of_gt (rk_strictMono v hj2 h'))

lemma rk_lt_wt (v : Fin n → 𝔽) {j : Fin n} (hj : v j ≠ 0) : rk v j < wt v := by
  unfold rk wt supp
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, ?_, ?_⟩
    · simp [hj]
    · simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2

lemma splitLo_apply (v : Fin n → 𝔽) (j : Fin n) :
    splitLo v j = if rk v j < (wt v + 1) / 2 then v j else 0 := rfl

lemma wt_splitLo_le (v : Fin n → 𝔽) : wt (splitLo v) ≤ (wt v + 1) / 2 := by
  have hsub : supp (splitLo v) ⊆ (supp v).filter (fun j => rk v j < (wt v + 1) / 2) := by
    intro j hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [splitLo_apply] at hj
    split_ifs at hj with h
    · exact ⟨hj, h⟩
    · exact absurd rfl hj
  calc wt (splitLo v) = (supp (splitLo v)).card := rfl
    _ ≤ ((supp v).filter (fun j => rk v j < (wt v + 1) / 2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range ((wt v + 1) / 2)).card := by
        apply Finset.card_le_card_of_injOn (rk v)
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp only [Finset.coe_range, Set.mem_Iio]
          exact hj.2
        · exact (rk_injOn v).mono (by
            intro j hj
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
            exact hj.1)
    _ = (wt v + 1) / 2 := Finset.card_range _

lemma wt_splitHi_le (v : Fin n → 𝔽) : wt (splitHi v) ≤ (wt v + 1) / 2 := by
  have hsub : supp (splitHi v) ⊆ (supp v).filter (fun j => ¬ rk v j < (wt v + 1) / 2) := by
    intro j hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simp only [splitHi, Pi.sub_apply, splitLo_apply] at hj
    split_ifs at hj with h
    · simp at hj
    · exact ⟨by simpa using hj, h⟩
  have hcard : ((supp v).filter (fun j => ¬ rk v j < (wt v + 1) / 2)).card
      ≤ (Finset.Ico ((wt v + 1) / 2) (wt v)).card := by
    apply Finset.card_le_card_of_injOn (rk v)
    · intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_Ico, Set.mem_Ico]
      refine ⟨by omega, ?_⟩
      apply rk_lt_wt
      have := hj.1
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    · exact (rk_injOn v).mono (by
        intro j hj
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
        exact hj.1)
  rw [Nat.card_Ico] at hcard
  have h3 : wt (splitHi v) ≤ ((supp v).filter (fun j => ¬ rk v j < (wt v + 1) / 2)).card :=
    Finset.card_le_card hsub
  omega

lemma clog_step (b : ℕ) (hb : 2 ≤ b) : Nat.clog 2 ((b + 1) / 2) + 1 = Nat.clog 2 b := by
  rw [Nat.clog_of_two_le (by norm_num) hb]
  have : b + 2 - 1 = b + 1 := by omega
  rw [this]

lemma levels_le (M : Matrix (Fin n) (Fin n) 𝔽) (lst : (Fin n → 𝔽) → List (Fin n → 𝔽))
    (test : (Fin n → 𝔽) → Bool) :
    ∀ (f : ℕ) (v : Fin n → 𝔽) (b : ℕ), wt v ≤ b →
      (extractRun M lst test f v).2.1 ≤ Nat.clog 2 b + 1 := by
  intro f
  induction f with
  | zero =>
    intro v b _
    simp [extractRun]
  | succ f ih =>
    intro v b hb
    simp only [extractRun]
    split_ifs with hw h0 h1
    · simp
    · simp only
      have h2 : 2 ≤ b := by omega
      have := ih (splitLo v) ((b + 1) / 2) (le_trans (wt_splitLo_le v) (by omega))
      rw [← clog_step b h2]
      omega
    · simp only
      have h2 : 2 ≤ b := by omega
      have := ih (splitHi v) ((b + 1) / 2) (le_trans (wt_splitHi_le v) (by omega))
      rw [← clog_step b h2]
      omega
    · simp

lemma splitLo_add_splitHi (v : Fin n → 𝔽) : splitLo v + splitHi v = v := by
  simp [splitHi]

lemma run_props (M : Matrix (Fin n) (Fin n) 𝔽) (V : Submodule 𝔽 (Fin n → 𝔽))
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽)))
    (lst : (Fin n → 𝔽) → List (Fin n → 𝔽)) (test : (Fin n → 𝔽) → Bool) :
    ∀ (f : ℕ) (v : Fin n → 𝔽), v ∉ WG V G →
      (∀ u ∈ (extractRun M lst test f v).2.2, u ∈ WG V G → M *ᵥ u ∈ lst u) →
      (∀ u ∈ (extractRun M lst test f v).2.2, select M u (lst u) ≠ M *ᵥ u → test u = false) →
      (∀ u ∈ (extractRun M lst test f v).2.2, test u = false → select M u (lst u) ≠ M *ᵥ u) →
      (extractRun M lst test f v).1.2 = M *ᵥ (extractRun M lst test f v).1.1 ∧
        (extractRun M lst test f v).1.1 ∉ WG V G := by
  intro f
  induction f with
  | zero =>
    intro v hv _ _ _
    exact ⟨rfl, hv⟩
  | succ f ih =>
    intro v hv h1 h2 hone
    simp only [extractRun] at h1 h2 hone ⊢
    split_ifs at h1 h2 hone ⊢ with hw ht0 ht1
    · exact ⟨rfl, hv⟩
    · -- recurse on v0
      simp only at h1 h2 hone ⊢
      have hmem : splitLo v ∈ [splitLo v, splitHi v] ++
          (extractRun M lst test f (splitLo v)).2.2 := by simp
      have hsel := hone _ hmem ht0
      have hv0 : splitLo v ∉ WG V G := by
        intro hin
        exact hsel (select_eq_of_mem M _ _ (h1 _ hmem hin))
      apply ih (splitLo v) hv0
      · intro u hu; exact h1 u (List.mem_append_right _ hu)
      · intro u hu; exact h2 u (List.mem_append_right _ hu)
      · intro u hu; exact hone u (List.mem_append_right _ hu)
    · simp only at h1 h2 hone ⊢
      have hmem : splitHi v ∈ [splitLo v, splitHi v] ++
          (extractRun M lst test f (splitHi v)).2.2 := by simp
      have hsel := hone _ hmem ht1
      have hv1 : splitHi v ∉ WG V G := by
        intro hin
        exact hsel (select_eq_of_mem M _ _ (h1 _ hmem hin))
      apply ih (splitHi v) hv1
      · intro u hu; exact h1 u (List.mem_append_right _ hu)
      · intro u hu; exact h2 u (List.mem_append_right _ hu)
      · intro u hu; exact hone u (List.mem_append_right _ hu)
    · simp only at h1 h2 hone ⊢
      have e0 : select M (splitLo v) (lst (splitLo v)) = M *ᵥ splitLo v := by
        by_contra hne
        have := h2 (splitLo v) (by simp) hne
        rw [this] at ht0
        exact ht0 rfl
      have e1 : select M (splitHi v) (lst (splitHi v)) = M *ᵥ splitHi v := by
        by_contra hne
        have := h2 (splitHi v) (by simp) hne
        rw [this] at ht1
        exact ht1 rfl
      refine ⟨?_, hv⟩
      rw [e0, e1, ← Matrix.mulVec_add, splitLo_add_splitHi]

lemma WG_lt (V : Submodule 𝔽 (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽)))
    (p : (Fin n → 𝔽) × (Fin n → 𝔽)) (hp : p.1 ∉ WG V G) :
    WG V G < WG V (G ++ [p]) := by
  have hle : WG V G ≤ WG V (G ++ [p]) := by
    unfold WG
    apply sup_le_sup_left
    apply Submodule.span_mono
    intro g hg
    obtain ⟨h, hh⟩ := hg
    exact ⟨h, List.mem_append_left _ hh⟩
  have hin : p.1 ∈ WG V (G ++ [p]) := by
    unfold WG
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    exact ⟨p.2, by simp⟩
  exact lt_of_le_of_ne hle (fun h => hp (h ▸ hin))

end P2M_efef41eb

theorem solution {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝔽)
    (V : Submodule 𝔽 (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (hG : Certified M G)
    (lst : (Fin n → 𝔽) → List (Fin n → 𝔽)) (test : (Fin n → 𝔽) → Bool) (v : Fin n → 𝔽)
    (b : ℕ)
    (h1 : ∀ u ∈ (extractRun M lst test n v).2.2, u ∈ WG V G → M *ᵥ u ∈ lst u)
    (h2 : ∀ u ∈ (extractRun M lst test n v).2.2, select M u (lst u) ≠ M *ᵥ u → test u = false)
    (hone : ∀ u ∈ (extractRun M lst test n v).2.2, test u = false → select M u (lst u) ≠ M *ᵥ u)
    (hv : v ∉ WG V G) (hwt : wt v ≤ b) :
    (extractRun M lst test n v).2.1 ≤ Nat.clog 2 b + 1 ∧
    (extractRun M lst test n v).1.2 = M *ᵥ (extractRun M lst test n v).1.1 ∧
    Certified M (G ++ [(extractRun M lst test n v).1]) ∧
    Module.finrank 𝔽 (WG V G) + 1 ≤
      Module.finrank 𝔽 (WG V (G ++ [(extractRun M lst test n v).1])) := by
  obtain ⟨hpair, hnot⟩ := P2M_efef41eb.run_props M V G lst test n v hv h1 h2 hone
  refine ⟨P2M_efef41eb.levels_le M lst test n v b hwt, hpair, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp' | hp'
    · exact hG p hp'
    · simp only [List.mem_singleton] at hp'
      rw [hp']
      exact hpair
  · exact Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt
      (P2M_efef41eb.WG_lt V G _ hnot))
