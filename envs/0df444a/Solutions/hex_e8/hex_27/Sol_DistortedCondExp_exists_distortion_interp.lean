-- Prove2me | solution 1 for DistortedCondExp.exists_distortion_interp
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:25:02.14596+00:00
-- url     : https://prove2.me/submissions/5a5d41c7-ead6-4838-9578-7ec9b8ae36f4

import Mathlib
import Definitions.hex_f3.hex_71.Def_DistortedCondExp_Distortion
import Definitions.hex_cc.hex_c3.Def_DistortedCondExp_Tree
import Definitions.hex_b3.hex_04.Def_DistortedCondExp_Dynamic
import Theorems.hex_4f.hex_f0.Thm_DistortedCondExp_q_mem_Ioo

open MeasureTheory Set
open DistortedCondExp

private lemma lev_le {N : ℕ} (i : ℕ) (ω : Path N) : lev i ω ≤ i := by
  unfold lev
  have hsub : (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true) ⊆
      Finset.univ.filter fun m : Fin N => (m : ℕ) < i := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact hm.1
  calc
    (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true).card
        ≤ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i).card := Finset.card_le_card hsub
    _ ≤ (Finset.range i).card := by
      refine Finset.card_le_card_of_injOn (fun m : Fin N => (m : ℕ)) ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hm ⊢
        exact hm
      · intro m₁ _ m₂ _ h
        exact Fin.ext h
    _ = i := Finset.card_range i

private lemma lev_mono {N : ℕ} {i n : ℕ} (hin : i ≤ n) (ω : Path N) :
    lev i ω ≤ lev n ω := by
  unfold lev
  refine Finset.card_le_card ?_
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact ⟨lt_of_lt_of_le hm.1 hin, hm.2⟩

private lemma lev_le_add {N : ℕ} {i n : ℕ} (hin : i ≤ n) (ω : Path N) :
    lev n ω ≤ lev i ω + (n - i) := by
  unfold lev
  have hsub : (Finset.univ.filter fun m : Fin N => (m : ℕ) < n ∧ ω m = true) ⊆
      (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true) ∪
      (Finset.univ.filter fun m : Fin N => i ≤ (m : ℕ) ∧ (m : ℕ) < n) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hm ⊢
    by_cases hlt : (m : ℕ) < i
    · exact Or.inl ⟨hlt, hm.2⟩
    · exact Or.inr ⟨by omega, hm.1⟩
  have hcard_diff : (Finset.univ.filter fun m : Fin N => i ≤ (m : ℕ) ∧ (m : ℕ) < n).card ≤
      n - i := by
    calc
      (Finset.univ.filter fun m : Fin N => i ≤ (m : ℕ) ∧ (m : ℕ) < n).card
          ≤ (Finset.range (n - i)).card := by
            refine Finset.card_le_card_of_injOn (fun m : Fin N => (m : ℕ) - i) ?_ ?_
            · intro m hm
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range] at hm ⊢
              omega
            · intro m₁ hm₁ m₂ hm₂ h
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
              dsimp only at h
              exact Fin.ext (by omega)
      _ = n - i := Finset.card_range (n - i)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma exists_path_lev_eq {N i n j k : ℕ} (hin : i ≤ n) (hnN : n ≤ N) (hji : j ≤ i)
    (hjk : j ≤ k) (hk : k ≤ j + (n - i)) :
    ∃ ω : Path N, lev i ω = j ∧ lev n ω = k := by
  let ω : Path N := fun m => decide ((m : ℕ) < j ∨ (i ≤ (m : ℕ) ∧ (m : ℕ) < i + (k - j)))
  refine ⟨ω, ?_, ?_⟩
  · unfold lev
    have hcard : (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true).card =
        (Finset.range j).card := by
      refine Finset.card_bij (fun m _ => (m : ℕ)) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, ω,
          decide_eq_true_eq] at hm ⊢
        omega
      · intro m₁ _ m₂ _ h
        exact Fin.ext h
      · intro a ha
        simp only [Finset.mem_range] at ha
        refine ⟨⟨a, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω, decide_eq_true_eq]
        omega
    rw [hcard, Finset.card_range]
  · unfold lev
    have hsplit : (Finset.univ.filter fun m : Fin N => (m : ℕ) < n ∧ ω m = true) =
        (Finset.univ.filter fun m : Fin N => (m : ℕ) < j) ∪
        (Finset.univ.filter fun m : Fin N => i ≤ (m : ℕ) ∧ (m : ℕ) < i + (k - j)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ω,
        decide_eq_true_eq]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter fun m : Fin N => (m : ℕ) < j)
        (Finset.univ.filter fun m : Fin N => i ≤ (m : ℕ) ∧ (m : ℕ) < i + (k - j)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hc1 : (Finset.univ.filter fun m : Fin N => (m : ℕ) < j).card = j := by
      have : (Finset.univ.filter fun m : Fin N => (m : ℕ) < j).card = (Finset.range j).card := by
        refine Finset.card_bij (fun m _ => (m : ℕ)) ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hm ⊢; exact hm
        · intro m₁ _ m₂ _ h; exact Fin.ext h
        · intro a ha
          simp only [Finset.mem_range] at ha
          refine ⟨⟨a, by omega⟩, ?_, rfl⟩
          simp [ha]
      rw [this, Finset.card_range]
    have hc2 : (Finset.univ.filter fun m : Fin N => i ≤ (m : ℕ) ∧ (m : ℕ) < i + (k - j)).card =
        k - j := by
      have : (Finset.univ.filter fun m : Fin N => i ≤ (m : ℕ) ∧ (m : ℕ) < i + (k - j)).card =
          (Finset.range (k - j)).card := by
        refine Finset.card_bij (fun m _ => (m : ℕ) - i) ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hm ⊢
          omega
        · intro m₁ hm₁ m₂ hm₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
          exact Fin.ext (by omega)
        · intro a ha
          simp only [Finset.mem_range] at ha
          refine ⟨⟨i + a, by omega⟩, ?_, show (i + a) - i = a by omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [this, Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega

private lemma pathWeight_pos {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (ω : Path N) :
    0 < pathWeight r ω := by
  unfold pathWeight
  refine Finset.prod_pos fun m _ => ?_
  have hrm := hr m (lev m ω) (lev_le m ω) m.isLt
  split_ifs
  · exact hrm.1
  · linarith

open Classical in
private lemma prob_pos_of_mem {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) {A : Set (Path N)} {ω₀ : Path N}
    (hω₀ : ω₀ ∈ A) : 0 < prob r A := by
  unfold prob
  simp only [Finset.sum_filter]
  have hle : (if ω₀ ∈ A then pathWeight r ω₀ else 0) ≤
      ∑ ω : Path N, if ω ∈ A then pathWeight r ω else 0 := by
    refine Finset.single_le_sum (f := fun ω : Path N => if ω ∈ A then pathWeight r ω else 0)
      (fun ω _ => ?_) (Finset.mem_univ ω₀)
    split_ifs
    · exact le_of_lt (pathWeight_pos hr ω)
    · exact le_rfl
  rw [if_pos hω₀] at hle
  exact lt_of_lt_of_le (pathWeight_pos hr ω₀) hle

private lemma prob_union_disjoint {N : ℕ} (r : ℕ → ℕ → ℝ) {A B : Set (Path N)}
    (h : Disjoint A B) : prob r (A ∪ B) = prob r A + prob r B := by
  unfold prob
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B
  · exact False.elim (Set.disjoint_left.mp h hA hB)
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

private lemma prob_empty {N : ℕ} (r : ℕ → ℕ → ℝ) : prob r (∅ : Set (Path N)) = 0 := by
  unfold prob
  simp only [Finset.sum_filter]
  simp

private lemma X_eq_iff_lev_eq {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ i) (ω : Path N) :
    X x i ω = x i j ↔ lev i ω = j := by
  unfold X
  have hmono := htree.1 i hi
  constructor
  · intro h
    exact hmono.injOn (lev_le i ω) hj h
  · intro h
    rw [h]

private lemma X_ge_iff_lev_ge {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {n k : ℕ} (hn : n ≤ N) (hk : k ≤ n) (ω : Path N) :
    x n k ≤ X x n ω ↔ k ≤ lev n ω := by
  unfold X
  exact (htree.1 n hn).le_iff_le hk (lev_le n ω)

private lemma exists_interval_of_mem_Ico {m : ℕ} (a : Fin (m + 1) → ℝ)
    (ha0 : a 0 = 0) (ham : a ⟨m, Nat.lt_succ_self m⟩ = 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ t : Fin m, a t.castSucc ≤ u ∧ u < a t.succ := by
  have haux : ∀ k, (hk : k ≤ m) → a ⟨k, Nat.lt_succ_of_le hk⟩ > u →
      ∃ t : Fin m, a t.castSucc ≤ u ∧ u < a t.succ := by
    intro k
    induction k with
    | zero =>
      intro _ hgt
      change a 0 > u at hgt
      linarith
    | succ k ih =>
      intro hk hgt
      by_cases hle : a ⟨k, by omega⟩ ≤ u
      · exact ⟨⟨k, by omega⟩, hle, hgt⟩
      · push Not at hle
        exact ih (by omega) hle
  exact haux m le_rfl (by linarith)

private lemma exists_distortion_of_strictMono {m : ℕ} (hm : 0 < m) (a b : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (hb : StrictMono b)
    (ha0 : a 0 = 0) (ham : a ⟨m, Nat.lt_succ_self m⟩ = 1)
    (hb0 : b 0 = 0) (hbm : b ⟨m, Nat.lt_succ_self m⟩ = 1) :
    ∃ f : ℝ → ℝ, IsDistortion f ∧ ∀ r : Fin (m + 1), f (a r) = b r := by
  let slope : Fin m → ℝ := fun t => (b t.succ - b t.castSucc) / (a t.succ - a t.castSucc)
  have hslope_pos : ∀ t : Fin m, 0 < slope t := fun t =>
    div_pos (sub_pos.mpr (hb t.castSucc_lt_succ)) (sub_pos.mpr (ha t.castSucc_lt_succ))
  let piece : Fin m → ℝ → ℝ := fun t u =>
    slope t * (min (max u (a t.castSucc)) (a t.succ) - a t.castSucc)
  let f : ℝ → ℝ := fun u => ∑ t : Fin m, piece t u
  have hpiece_mono : ∀ t : Fin m, Monotone (piece t) := by
    intro t u v huv
    dsimp only [piece]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hslope_pos t))
    have h1 : max u (a t.castSucc) ≤ max v (a t.castSucc) := max_le_max_right _ huv
    have h2 : min (max u (a t.castSucc)) (a t.succ) ≤ min (max v (a t.castSucc)) (a t.succ) :=
      min_le_min_right _ h1
    linarith
  have hf_interp : ∀ r : Fin (m + 1), f (a r) = b r := by
    intro r
    have haux : ∀ k, (hk : k ≤ m) → f (a ⟨k, Nat.lt_succ_of_le hk⟩) = b ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        change ∑ t : Fin m, piece t (a 0) = b 0
        rw [hb0]
        refine Finset.sum_eq_zero fun t _ => ?_
        dsimp only [piece]
        have hle1 : a 0 ≤ a t.castSucc := ha.monotone (Fin.zero_le _)
        have hle2 : a t.castSucc ≤ a t.succ := le_of_lt (ha t.castSucc_lt_succ)
        rw [max_eq_right hle1, min_eq_left hle2, sub_self, mul_zero]
      | succ k ih =>
        intro hk
        have hdiff : f (a ⟨k + 1, Nat.lt_succ_of_le hk⟩) - f (a ⟨k, by omega⟩) =
            b ⟨k + 1, Nat.lt_succ_of_le hk⟩ - b ⟨k, by omega⟩ := by
          dsimp only [f]
          rw [← Finset.sum_sub_distrib]
          have hsingle : ∀ t : Fin m, t ≠ ⟨k, by omega⟩ →
              piece t (a ⟨k + 1, Nat.lt_succ_of_le hk⟩) - piece t (a ⟨k, by omega⟩) = 0 := by
            intro t ht
            have hne : (t : ℕ) ≠ k := fun h => ht (Fin.ext h)
            dsimp only [piece]
            by_cases hlt : (t : ℕ) < k
            · have h1 : a t.castSucc ≤ a ⟨k, by omega⟩ :=
                ha.monotone (Fin.mk_le_mk.mpr (by omega))
              have h2 : a t.succ ≤ a ⟨k, by omega⟩ :=
                ha.monotone (Fin.mk_le_mk.mpr (by omega))
              have h3 : a t.castSucc ≤ a ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
                ha.monotone (Fin.mk_le_mk.mpr (by omega))
              have h4 : a t.succ ≤ a ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
                ha.monotone (Fin.mk_le_mk.mpr (by omega))
              rw [max_eq_left h3, min_eq_right h4, max_eq_left h1, min_eq_right h2, sub_self]
            · have hgt : k + 1 ≤ (t : ℕ) := by omega
              have h1 : a ⟨k + 1, Nat.lt_succ_of_le hk⟩ ≤ a t.castSucc :=
                ha.monotone (Fin.mk_le_mk.mpr hgt)
              have h2 : a ⟨k, by omega⟩ ≤ a t.castSucc :=
                ha.monotone (Fin.mk_le_mk.mpr (by omega))
              have h3 : a t.castSucc ≤ a t.succ := le_of_lt (ha t.castSucc_lt_succ)
              rw [max_eq_right h1, min_eq_left h3, max_eq_right h2, min_eq_left h3, sub_self]
          rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun t _ ht => hsingle t ht) (by simp)]
          dsimp only [piece, slope]
          have hle : a (⟨k, by omega⟩ : Fin m).castSucc ≤ a (⟨k, by omega⟩ : Fin m).succ :=
            le_of_lt (ha (Fin.castSucc_lt_succ (i := (⟨k, by omega⟩ : Fin m))))
          have hne_a : a (⟨k, by omega⟩ : Fin m).succ - a (⟨k, by omega⟩ : Fin m).castSucc ≠ 0 :=
            ne_of_gt (sub_pos.mpr (ha (Fin.castSucc_lt_succ (i := (⟨k, by omega⟩ : Fin m)))))
          have hcs : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
          have hsc : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
          rw [hcs, hsc] at hle hne_a ⊢
          rw [max_eq_left hle, min_eq_right le_rfl, max_eq_right le_rfl, min_eq_left hle,
            sub_self, mul_zero, sub_zero, div_mul_cancel₀ _ hne_a]
        have hprev := ih (by omega)
        linarith
    exact haux r.1 (Nat.lt_succ_iff.mp r.2)
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, hf_interp⟩
  · have hcont : Continuous f := by
      dsimp only [f, piece]
      fun_prop
    exact hcont.continuousOn
  · intro u hu v hv huv
    obtain ⟨t, htu, hut⟩ := exists_interval_of_mem_Ico a ha0 ham hu.1 (lt_of_lt_of_le huv hv.2)
    dsimp only [f]
    refine Finset.sum_lt_sum (fun t' _ => hpiece_mono t' (le_of_lt huv)) ⟨t, Finset.mem_univ t, ?_⟩
    dsimp only [piece]
    refine mul_lt_mul_of_pos_left ?_ (hslope_pos t)
    have hu_eq : min (max u (a t.castSucc)) (a t.succ) = u := by
      rw [max_eq_left htu, min_eq_left (le_of_lt hut)]
    have hv_eq : min (max v (a t.castSucc)) (a t.succ) = min v (a t.succ) := by
      rw [max_eq_left (htu.trans (le_of_lt huv))]
    rw [hu_eq, hv_eq]
    have hlt : u < min v (a t.succ) := lt_min huv hut
    linarith
  · calc f 0 = f (a 0) := by rw [ha0]
      _ = b 0 := hf_interp 0
      _ = 0 := hb0
  · calc f 1 = f (a ⟨m, Nat.lt_succ_self m⟩) := by rw [ham]
      _ = b ⟨m, Nat.lt_succ_self m⟩ := hf_interp ⟨m, Nat.lt_succ_self m⟩
      _ = 1 := hbm

private lemma cprob_survival_props {N i n j : ℕ} {x p r : ℕ → ℕ → ℝ}
    (htree : IsBinomialTree N x p)
    (hr : ∀ m l, l ≤ m → m < N → 0 < r m l ∧ r m l < 1)
    (hin : i < n) (hnN : n ≤ N) (hji : j ≤ i) :
    let B : Set (Path N) := {ω : Path N | X x i ω = x i j}
    let S : ℕ → ℝ := fun k => cprob r {ω : Path N | x n k ≤ X x n ω} B
    (∀ k, k ≤ j → S k = 1) ∧
    (∀ k, k ≤ n → j + (n - i) < k → S k = 0) ∧
    (0 < S (j + (n - i))) ∧
    (∀ k, j ≤ k → k < j + (n - i) → S (k + 1) < S k) := by
  intro B S
  have hiN : i ≤ N := le_trans (le_of_lt hin) hnN
  have hB_eq : B = {ω : Path N | lev i ω = j} := by
    ext ω; exact X_eq_iff_lev_eq htree hiN hji ω
  have hB_pos : 0 < prob r B := by
    obtain ⟨ω₀, hω₀, _⟩ := exists_path_lev_eq (le_of_lt hin) hnN hji le_rfl (by omega)
    rw [hB_eq]
    exact prob_pos_of_mem hr hω₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hkj
    dsimp only [S, cprob]
    have hinter : {ω : Path N | x n k ≤ X x n ω} ∩ B = B := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
      intro hB
      rw [hB_eq] at hB
      simp only [mem_ofPred_eq] at hB
      rw [X_ge_iff_lev_ge htree hnN (by omega)]
      have := lev_mono (le_of_lt hin) ω
      omega
    rw [hinter, div_self (ne_of_gt hB_pos)]
  · intro k hkn hkgt
    dsimp only [S, cprob]
    have hinter : {ω : Path N | x n k ≤ X x n ω} ∩ B = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hge hB
      rw [hB_eq] at hB
      simp only [mem_ofPred_eq] at hB
      rw [X_ge_iff_lev_ge htree hnN hkn] at hge
      have := lev_le_add (le_of_lt hin) ω
      omega
    rw [hinter, prob_empty, zero_div]
  · dsimp only [S, cprob]
    refine div_pos ?_ hB_pos
    obtain ⟨ω₀, hωi, hωn⟩ := exists_path_lev_eq (le_of_lt hin) hnN hji (by omega) le_rfl
    refine prob_pos_of_mem hr (ω₀ := ω₀) ?_
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rw [X_ge_iff_lev_ge htree hnN (by omega)]; omega
    · rw [hB_eq]; exact hωi
  · intro k hjk hklt
    dsimp only [S, cprob]
    refine div_lt_div_of_pos_right ?_ hB_pos
    have hsplit : {ω : Path N | x n k ≤ X x n ω} ∩ B =
        ({ω : Path N | lev n ω = k} ∩ B) ∪ ({ω : Path N | x n (k + 1) ≤ X x n ω} ∩ B) := by
      ext ω
      simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
      rw [X_ge_iff_lev_ge htree hnN (by omega), X_ge_iff_lev_ge htree hnN (by omega)]
      constructor
      · rintro ⟨hle, hB⟩
        by_cases hEq : lev n ω = k
        · exact Or.inl ⟨hEq, hB⟩
        · exact Or.inr ⟨by omega, hB⟩
      · rintro (⟨hEq, hB⟩ | ⟨hle, hB⟩)
        · exact ⟨by omega, hB⟩
        · exact ⟨by omega, hB⟩
    have hdisj : Disjoint ({ω : Path N | lev n ω = k} ∩ B)
        ({ω : Path N | x n (k + 1) ≤ X x n ω} ∩ B) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2
      rw [X_ge_iff_lev_ge htree hnN (by omega)] at h2
      omega
    rw [hsplit, prob_union_disjoint r hdisj]
    have hpos : 0 < prob r ({ω : Path N | lev n ω = k} ∩ B) := by
      obtain ⟨ω₀, hωi, hωn⟩ := exists_path_lev_eq (le_of_lt hin) hnN hji hjk (by omega)
      refine prob_pos_of_mem hr (ω₀ := ω₀) ?_
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨hωn, by rw [hB_eq]; exact hωi⟩
    linarith

theorem solution (N : ℕ) (x p : ℕ → ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ) :
    ∀ i n j, i < n → n ≤ N → j ≤ i → ∃ f : ℝ → ℝ, IsDistortion f ∧
      ∀ k, k ≤ n →
        f (cprob p {ω : Path N | x n k ≤ X x n ω} {ω : Path N | X x i ω = x i j}) =
          cprob (qPlus N x p φ) {ω : Path N | x n k ≤ X x n ω}
            {ω : Path N | X x i ω = x i j} := by
  intro i n j hin hnN hji
  set q := qPlus N x p φ
  have hq : ∀ m l, l ≤ m → m < N → 0 < q m l ∧ q m l < 1 :=
    q_mem_Ioo N x p φ htree hφ h314
  set B : Set (Path N) := {ω : Path N | X x i ω = x i j}
  set Sp : ℕ → ℝ := fun k => cprob p {ω : Path N | x n k ≤ X x n ω} B
  set Sq : ℕ → ℝ := fun k => cprob q {ω : Path N | x n k ≤ X x n ω} B
  obtain ⟨hSp1, hSp0, hSp_pos, hSp_dec⟩ := cprob_survival_props htree htree.2 hin hnN hji
  obtain ⟨hSq1, hSq0, hSq_pos, hSq_dec⟩ := cprob_survival_props htree hq hin hnN hji
  dsimp only at hSp1 hSp0 hSp_pos hSp_dec hSq1 hSq0 hSq_pos hSq_dec
  set m := n - i + 1
  have hm : 0 < m := Nat.succ_pos _
  let a : Fin (m + 1) → ℝ := fun t => if (t : ℕ) = 0 then 0 else Sp (j + m - (t : ℕ))
  let b : Fin (m + 1) → ℝ := fun t => if (t : ℕ) = 0 then 0 else Sq (j + m - (t : ℕ))
  have hS_strict : ∀ (S : ℕ → ℝ), 0 < S (j + (n - i)) →
      (∀ k, j ≤ k → k < j + (n - i) → S (k + 1) < S k) →
      StrictMono (fun t : Fin (m + 1) => if (t : ℕ) = 0 then 0 else S (j + m - (t : ℕ))) := by
    intro S hSpos hSdec
    have hstep : ∀ t : ℕ, (ht : t < m) →
        (if t = 0 then 0 else S (j + m - t)) < (if t + 1 = 0 then 0 else S (j + m - (t + 1))) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, m]
        have hEq : j + (n - i + 1) - 1 = j + (n - i) := by omega
        rw [hEq]
        exact hSpos
      · simp only [ht0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hEq : j + m - t = (j + m - (t + 1)) + 1 := by omega
        rw [hEq]
        exact hSdec (j + m - (t + 1)) (by omega) (by omega)
    intro t₁ t₂ hlt
    have hlt' : (t₁ : ℕ) < (t₂ : ℕ) := hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt'
    have haux : ∀ d', (t₁ : ℕ) + d' + 1 ≤ m →
        (if (t₁ : ℕ) = 0 then 0 else S (j + m - (t₁ : ℕ))) <
          (if (t₁ : ℕ) + d' + 1 = 0 then 0 else S (j + m - ((t₁ : ℕ) + d' + 1))) := by
      intro d'
      induction d' with
      | zero =>
        intro hle
        exact hstep t₁ (by omega)
      | succ d' ih =>
        intro hle
        exact (ih (by omega)).trans (hstep ((t₁ : ℕ) + d' + 1) (by omega))
    have hres := haux d (by omega)
    simpa [hd] using hres
  have ha : StrictMono a := hS_strict Sp hSp_pos hSp_dec
  have hb : StrictMono b := hS_strict Sq hSq_pos hSq_dec
  have ha0 : a 0 = 0 := by simp [a]
  have hb0 : b 0 = 0 := by simp [b]
  have ham : a ⟨m, Nat.lt_succ_self m⟩ = 1 := by
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, m]
    have hEq : j + (n - i + 1) - (n - i + 1) = j := by omega
    rw [hEq]
    exact hSp1 j le_rfl
  have hbm : b ⟨m, Nat.lt_succ_self m⟩ = 1 := by
    simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, m]
    have hEq : j + (n - i + 1) - (n - i + 1) = j := by omega
    rw [hEq]
    exact hSq1 j le_rfl
  obtain ⟨f, hf_dist, hf_eq⟩ := exists_distortion_of_strictMono hm a b ha hb ha0 ham hb0 hbm
  refine ⟨f, hf_dist, fun k hk => ?_⟩
  change f (Sp k) = Sq k
  by_cases hkj : k ≤ j
  · dsimp only [Sp, Sq, B]
    rw [hSp1 k hkj, hSq1 k hkj, hf_dist.2.2.2]
  · by_cases hktop : j + (n - i) < k
    · dsimp only [Sp, Sq, B]
      rw [hSp0 k hk hktop, hSq0 k hk hktop, hf_dist.2.2.1]
    · set t : Fin (m + 1) := ⟨j + m - k, by omega⟩
      have ht_ne : (t : ℕ) ≠ 0 := by dsimp only [t, m]; omega
      have hk_eq : j + m - (t : ℕ) = k := by dsimp only [t, m]; omega
      have hat : a t = Sp k := by simp only [a, ht_ne, ↓reduceIte, hk_eq]
      have hbt : b t = Sq k := by simp only [b, ht_ne, ↓reduceIte, hk_eq]
      rw [← hat, ← hbt]
      exact hf_eq t
