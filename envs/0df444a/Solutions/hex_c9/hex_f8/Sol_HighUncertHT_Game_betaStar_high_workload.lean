-- Prove2me | solution 1 for HighUncertHT.Game.betaStar_high_workload
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:11:27.616812+00:00
-- url     : https://prove2.me/submissions/972befcd-bcec-433b-948c-8d9d425df21b

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority

namespace HighUncertHT.Game
open MeasureTheory

namespace PrioCore5

variable {L : ℕ} (S : Setting L) (n : ℕ) (a : ControlPath L)

/-- decision time of the `m`-th decision -/
noncomputable abbrev τ (m : ℕ) : ℝ := (priorityState S n a m).decisionTime S n
noncomputable abbrev fr (m : ℕ) : ℝ := (priorityState S n a m).free
noncomputable abbrev ch (m : ℕ) : Fin L := (priorityState S n a m).chosen S n
noncomputable abbrev nx (m : ℕ) (ℓ : Fin L) : ℕ := (priorityState S n a m).next ℓ

lemma fr_zero : fr S n a 0 = 0 := rfl

lemma nx_zero (ℓ : Fin L) : nx S n a 0 ℓ = 1 := rfl

lemma fr_succ (m : ℕ) : fr S n a (m + 1) = τ S n a m + jobSize a (nx S n a m (ch S n a m)) (ch S n a m) / n := rfl

lemma nx_succ (m : ℕ) (ℓ : Fin L) :
    nx S n a (m + 1) ℓ = if ℓ = ch S n a m then nx S n a m ℓ + 1 else nx S n a m ℓ := by
  show Function.update _ _ _ ℓ = _
  rw [Function.update_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma fr_le_τ (m : ℕ) : fr S n a m ≤ τ S n a m := le_max_left _ _

lemma lt_nx_of_lt_τ (m : ℕ) {s : ℝ} (h1 : fr S n a m ≤ s) (h2 : s < τ S n a m) (ℓ : Fin L) :
    s < (nx S n a m ℓ : ℝ) / n := by
  have h3 : s < Finset.univ.inf' ⟨S.first, Finset.mem_univ _⟩
      (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n) := by
    rcases lt_max_iff.1 h2 with h | h
    · exact absurd h1 (not_le.2 h)
    · exact h
  exact (Finset.lt_inf'_iff _).1 h3 ℓ (Finset.mem_univ _)

lemma chosen_le_τ (m : ℕ) : (nx S n a m (ch S n a m) : ℝ) / n ≤ τ S n a m := by
  have := Finset.max'_mem (Finset.univ.filter (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n ≤
    (priorityState S n a m).decisionTime S n)) (by
      obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
        ⟨S.first, Finset.mem_univ _⟩ (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n)
      exact ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hℓ.symm.le.trans (le_max_right _ _)⟩⟩)
  exact (Finset.mem_filter.1 this).2

lemma le_chosen (m : ℕ) (ℓ : Fin L) (h : (nx S n a m ℓ : ℝ) / n ≤ τ S n a m) : ℓ ≤ ch S n a m :=
  Finset.le_max' (Finset.univ.filter (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n ≤
    (priorityState S n a m).decisionTime S n)) ℓ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

lemma jobSize_nonneg {n : ℕ} {a : ControlPath L} (ha : a ∈ pathSpace S n) (k : ℕ) (ℓ : Fin L) :
    0 ≤ jobSize a k ℓ := (ha (k - 1)).2 ℓ

variable {S n a}

lemma τ_le_fr_succ (_hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : τ S n a m ≤ fr S n a (m + 1) := by
  rw [fr_succ]
  have : (0 : ℝ) ≤ jobSize a (nx S n a m (ch S n a m)) (ch S n a m) / n :=
    div_nonneg (jobSize_nonneg S ha _ _) (Nat.cast_nonneg _)
  linarith

lemma τ_le_τ_succ (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : τ S n a m ≤ τ S n a (m + 1) :=
  (τ_le_fr_succ hn ha m).trans (fr_le_τ S n a _)

lemma τ_mono (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) : Monotone (τ S n a) :=
  monotone_nat_of_le_succ (τ_le_τ_succ hn ha)

lemma fr_mono (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) : Monotone (fr S n a) :=
  monotone_nat_of_le_succ (fun m => (fr_le_τ S n a m).trans (τ_le_fr_succ hn ha m))

lemma fr_nonneg (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : 0 ≤ fr S n a m :=
  (fr_zero S n a).symm.le.trans (fr_mono hn ha (Nat.zero_le m))

lemma τ_nonneg (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : 0 ≤ τ S n a m :=
  (fr_nonneg hn ha m).trans (fr_le_τ S n a m)

lemma fr_succ_le_τ (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {m m' : ℕ} (h : m < m') :
    fr S n a (m + 1) ≤ τ S n a m' :=
  (fr_le_τ S n a _).trans (τ_mono hn ha h)

lemma nx_pos (m : ℕ) (ℓ : Fin L) : 1 ≤ nx S n a m ℓ := by
  induction m with
  | zero => simp [nx_zero]
  | succ m ih => rw [nx_succ]; split_ifs <;> omega

lemma npos (hn : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast hn

/-- served-count bound: `next_m ℓ - 1 ≤ n τ_m`. -/
lemma nx_sub_one_le (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) (ℓ : Fin L) :
    (nx S n a m ℓ : ℝ) - 1 ≤ n * τ S n a m := by
  have hn' := npos hn
  induction m with
  | zero =>
    rw [nx_zero]; simp only [Nat.cast_one, sub_self]
    exact mul_nonneg hn'.le (τ_nonneg hn ha 0)
  | succ m ih =>
    have hτ := τ_le_τ_succ hn ha m
    rw [nx_succ]
    split_ifs with h
    · subst h
      have := chosen_le_τ S n a m
      rw [div_le_iff₀ hn'] at this
      push_cast
      nlinarith
    · nlinarith

lemma nx_succ_sub_one_le (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) (ℓ : Fin L) :
    (nx S n a (m + 1) ℓ : ℝ) - 1 ≤ n * τ S n a m := by
  have hn' := npos hn
  rw [nx_succ]
  split_ifs with h
  · subst h
    have := chosen_le_τ S n a m
    rw [div_le_iff₀ hn'] at this
    push_cast
    linarith
  · exact nx_sub_one_le hn ha m ℓ

lemma sum_nx (m : ℕ) : ∑ ℓ, nx S n a m ℓ = m + L := by
  induction m with
  | zero => simp [nx_zero]
  | succ m ih =>
    simp_rw [nx_succ]
    rw [Finset.sum_ite, Finset.filter_eq' Finset.univ (ch S n a m)]
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ => ℓ = ch S n a m)
      (fun ℓ => nx S n a m ℓ)
    rw [Finset.filter_eq' Finset.univ (ch S n a m)] at h1
    simp only [Finset.mem_univ, if_true, Finset.sum_singleton] at h1 ⊢
    omega

lemma exists_τ_gt (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (t : ℝ) : ∃ M, t < τ S n a M := by
  have hn' := npos hn
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast S.one_le_L
  obtain ⟨M, hM⟩ := exists_nat_gt (L * n * t)
  refine ⟨M, ?_⟩
  have key : (M : ℝ) ≤ L * (n * τ S n a M) := by
    have h1 : ((∑ ℓ, nx S n a M ℓ : ℕ) : ℝ) = M + L := by exact_mod_cast sum_nx M
    have h2 : ∑ ℓ : Fin L, ((nx S n a M ℓ : ℝ) - 1) ≤ ∑ ℓ : Fin L, (n * τ S n a M) :=
      Finset.sum_le_sum fun ℓ _ => nx_sub_one_le hn ha M ℓ
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h1] at h2
    simpa using h2
  by_contra hcon
  push Not at hcon
  have : L * (n * τ S n a M) ≤ L * n * t := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hcon (by positivity)
  linarith


/-- the clipped length `|[x, y) ∩ [0, t]|` -/
def clip (t x y : ℝ) : ℝ := min y t - min x t

lemma clip_nonneg {t x y : ℝ} (h : x ≤ y) : 0 ≤ clip t x y := by
  unfold clip; have := min_le_min_right t h; linarith

lemma clip_mono {s t x y : ℝ} (h : x ≤ y) (hst : s ≤ t) : clip s x y ≤ clip t x y := by
  unfold clip; simp only [min_def]; split_ifs <;> linarith

lemma clip_add (t x y z : ℝ) : clip t x y + clip t y z = clip t x z := by unfold clip; ring

lemma volume_piece {t x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    volume (Set.Icc 0 t ∩ Set.Ico x y) = ENNReal.ofReal (clip t x y) := by
  unfold clip
  rcases le_or_gt x t with hxt | hxt
  · rw [min_eq_left hxt]
    apply le_antisymm
    · calc volume (Set.Icc 0 t ∩ Set.Ico x y) ≤ volume (Set.Icc x (min y t)) := by
            apply measure_mono
            intro s ⟨⟨_, h2⟩, ⟨h3, h4⟩⟩
            exact ⟨h3, le_min h4.le h2⟩
        _ = _ := Real.volume_Icc
    · calc ENNReal.ofReal (min y t - x) = volume (Set.Ico x (min y t)) := Real.volume_Ico.symm
        _ ≤ _ := by
            apply measure_mono
            intro s ⟨h3, h4⟩
            exact ⟨⟨hx.trans h3, h4.le.trans (min_le_right _ _)⟩, ⟨h3, h4.trans_le (min_le_left _ _)⟩⟩
  · have e1 : min x t = t := min_eq_right hxt.le
    have e2 : min y t = t := min_eq_right (hxt.le.trans hxy)
    rw [e1, e2, sub_self, ENNReal.ofReal_zero]
    apply measure_mono_null (t := ∅) _ measure_empty
    intro s ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
    exact absurd (h3.trans h2) (not_le.2 hxt)

lemma serviceInterval_eq (m : ℕ) :
    serviceInterval S n a m = Set.Ico (τ S n a m) (fr S n a (m + 1)) := rfl

/-- **Representation of `β*ⁿ`** as a finite sum of clipped service lengths. -/
lemma betaStar_eq_sum (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} {M : ℕ}
    (hM : t ≤ τ S n a M) (ℓ : Fin L) :
    betaStar S n a t ℓ = ∑ m ∈ (Finset.range M).filter (fun m => ch S n a m = ℓ),
      clip t (τ S n a m) (fr S n a (m + 1)) := by
  set F := ⋃ m ∈ (Finset.range M).filter (fun m => ch S n a m = ℓ),
      Set.Icc 0 t ∩ Set.Ico (τ S n a m) (fr S n a (m + 1)) with hF
  have hU : volume (Set.Icc 0 t ∩
      ⋃ m ∈ {m : ℕ | (priorityState S n a m).chosen S n = ℓ}, serviceInterval S n a m) = volume F := by
    apply le_antisymm
    · calc _ ≤ volume (F ∪ {t}) := by
            apply measure_mono
            intro s ⟨hs, hs2⟩
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, serviceInterval_eq] at hs2
            obtain ⟨m, hm, hsm⟩ := hs2
            by_cases hmM : m < M
            · left
              simp only [hF, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
              exact ⟨m, ⟨hmM, hm⟩, hs, hsm⟩
            · right
              have := τ_mono hn ha (not_lt.1 hmM)
              exact le_antisymm hs.2 (hM.trans (this.trans hsm.1))
        _ ≤ volume F + volume ({t} : Set ℝ) := measure_union_le _ _
        _ = volume F := by rw [Real.volume_singleton, add_zero]
    · apply measure_mono
      intro s hs
      simp only [hF, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hs
      obtain ⟨m, ⟨_, hm⟩, hs1, hs2⟩ := hs
      refine ⟨hs1, ?_⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, serviceInterval_eq]
      exact ⟨m, hm, hs2⟩
  unfold betaStar
  rw [hU, hF, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro m _
      rw [volume_piece (τ_nonneg hn ha m) (τ_le_fr_succ hn ha m),
        ENNReal.toReal_ofReal (clip_nonneg (τ_le_fr_succ hn ha m))]
    · intro m _
      rw [volume_piece (τ_nonneg hn ha m) (τ_le_fr_succ hn ha m)]
      exact ENNReal.ofReal_ne_top
  · intro i _ j _ hij
    have key : ∀ i j, i < j → Disjoint (Set.Icc 0 t ∩ Set.Ico (τ S n a i) (fr S n a (i + 1)))
        (Set.Icc 0 t ∩ Set.Ico (τ S n a j) (fr S n a (j + 1))) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro s ⟨_, _, h1⟩ ⟨_, h2, _⟩
      exact absurd (h2.trans_lt h1) (not_lt.2 (fr_succ_le_τ hn ha hij))
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  · intro m _
    exact measurableSet_Icc.inter measurableSet_Ico


lemma sum_betaStar (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} {M : ℕ}
    (hM : t ≤ τ S n a M) :
    ∑ ℓ, betaStar S n a t ℓ = ∑ m ∈ Finset.range M, clip t (τ S n a m) (fr S n a (m + 1)) := by
  simp_rw [betaStar_eq_sum hn ha hM]
  exact Finset.sum_fiberwise (Finset.range M) (fun m => ch S n a m) _

lemma telescope (t : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, (clip t (fr S n a m) (τ S n a m) + clip t (τ S n a m) (fr S n a (m + 1)))
      = clip t 0 (fr S n a M) := by
  simp_rw [clip_add]
  unfold clip
  rw [Finset.sum_range_sub (fun m => min (fr S n a m) t), fr_zero]

lemma incr_bounds (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∀ ℓ, 0 ≤ betaStar S n a t ℓ - betaStar S n a s ℓ) ∧
    ∑ ℓ, (betaStar S n a t ℓ - betaStar S n a s ℓ) ≤ t - s := by
  obtain ⟨M, hM⟩ := exists_τ_gt hn ha t
  have hMs : s ≤ τ S n a M := hst.trans hM.le
  constructor
  · intro ℓ
    rw [betaStar_eq_sum hn ha hM.le, betaStar_eq_sum hn ha hMs, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun m _ => sub_nonneg.2 (clip_mono (τ_le_fr_succ hn ha m) hst)
  · rw [Finset.sum_sub_distrib, sum_betaStar hn ha hM.le, sum_betaStar hn ha hMs,
      ← Finset.sum_sub_distrib]
    have h1 := telescope (S := S) (n := n) (a := a) t M
    have h2 := telescope (S := S) (n := n) (a := a) s M
    have h3 : ∑ m ∈ Finset.range M, (clip t (τ S n a m) (fr S n a (m + 1)) -
        clip s (τ S n a m) (fr S n a (m + 1))) ≤
        ∑ m ∈ Finset.range M,
          ((clip t (fr S n a m) (τ S n a m) + clip t (τ S n a m) (fr S n a (m + 1))) -
          (clip s (fr S n a m) (τ S n a m) + clip s (τ S n a m) (fr S n a (m + 1)))) := by
      apply Finset.sum_le_sum
      intro m _
      have := clip_mono (fr_le_τ S n a m) hst
      linarith
    have h4 : ∑ m ∈ Finset.range M,
          ((clip t (fr S n a m) (τ S n a m) + clip t (τ S n a m) (fr S n a (m + 1))) -
          (clip s (fr S n a m) (τ S n a m) + clip s (τ S n a m) (fr S n a (m + 1)))) =
        clip t 0 (fr S n a M) - clip s 0 (fr S n a M) := by
      rw [Finset.sum_sub_distrib, h1, h2]
    rw [h4] at h3
    refine h3.trans ?_
    unfold clip
    have := fr_nonneg hn ha M
    simp only [min_def]; split_ifs <;> linarith

theorem betaStar_lipSim (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) : LipSim (betaStar S n a) := by
  refine ⟨fun ℓ => ?_, fun s t hs hst => ?_⟩
  · unfold betaStar
    have : volume (Set.Icc (0 : ℝ) 0 ∩
        ⋃ m ∈ {m : ℕ | (priorityState S n a m).chosen S n = ℓ}, serviceInterval S n a m) = 0 :=
      measure_mono_null Set.inter_subset_left (by simp)
    rw [this, ENNReal.toReal_zero]
  · obtain ⟨h1, h2⟩ := incr_bounds hn ha hs hst.le
    have hpos : 0 < t - s := sub_pos.2 hst
    have hle : ∀ ℓ, betaStar S n a t ℓ - betaStar S n a s ℓ ≤ t - s := by
      intro ℓ
      refine le_trans ?_ h2
      exact Finset.single_le_sum (f := fun ℓ => betaStar S n a t ℓ - betaStar S n a s ℓ)
        (fun ℓ _ => h1 ℓ) (Finset.mem_univ ℓ)
    refine ⟨fun ℓ => ⟨div_nonneg (h1 ℓ) hpos.le, (div_le_one hpos).2 (hle ℓ)⟩, ?_⟩
    rw [← Finset.sum_div]
    exact (div_le_one hpos).2 h2


lemma served_sum (M : ℕ) (ℓ : Fin L) :
    ∑ m ∈ (Finset.range M).filter (fun m => ch S n a m = ℓ), jobSize a (nx S n a m ℓ) ℓ =
      ∑ i ∈ Finset.range (nx S n a M ℓ - 1), (a i).2 ℓ := by
  induction M with
  | zero => simp [nx_zero]
  | succ M ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hpos := nx_pos (S := S) (n := n) (a := a) M ℓ
    split_ifs with h
    · rw [Finset.sum_insert (by simp), ih, nx_succ, if_pos h.symm]
      have e : nx S n a M ℓ + 1 - 1 = (nx S n a M ℓ - 1) + 1 := by omega
      rw [e, Finset.sum_range_succ, add_comm]
      unfold jobSize
      rfl
    · rw [ih, nx_succ, if_neg (Ne.symm h)]

lemma work_eq (hn : 1 ≤ n) (m : ℕ) :
    (n : ℝ) * (fr S n a (m + 1) - τ S n a m) = jobSize a (nx S n a m (ch S n a m)) (ch S n a m) := by
  rw [fr_succ]; field_simp [(npos hn).ne']; ring

lemma n_mul_betaStar_le (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} {M : ℕ}
    (hM : t ≤ τ S n a M) (hM' : ∀ m < M, τ S n a m ≤ t) (ℓ : Fin L) :
    (n : ℝ) * betaStar S n a t ℓ ≤ ∑ i ∈ Finset.range (nx S n a M ℓ - 1), (a i).2 ℓ := by
  rw [betaStar_eq_sum hn ha hM, ← served_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨hmM, hch⟩ := hm
  have hw := work_eq (S := S) (a := a) hn m
  rw [hch] at hw
  rw [← hw]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold clip
  rw [min_eq_left (hM' m hmM)]
  linarith [min_le_left (fr S n a (m + 1)) t]

lemma nx_sub_one_le_floor (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} {M : ℕ}
    (hM' : ∀ m < M, τ S n a m ≤ t) (ℓ : Fin L) : nx S n a M ℓ - 1 ≤ ⌊(n : ℝ) * t⌋₊ := by
  cases M with
  | zero => simp [nx_zero]
  | succ k =>
    apply Nat.le_floor
    have h1 := nx_succ_sub_one_le hn ha k ℓ
    have h2 := hM' k (Nat.lt_succ_self k)
    have hp := nx_pos (S := S) (n := n) (a := a) (k + 1) ℓ
    rw [Nat.cast_sub hp, Nat.cast_one]
    nlinarith [npos hn]

lemma exists_first (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (t : ℝ) :
    ∃ M, t ≤ τ S n a M ∧ ∀ m < M, τ S n a m ≤ t := by
  classical
  have hex : ∃ M, t ≤ τ S n a M := (exists_τ_gt hn ha t).imp fun _ h => h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm => ?_⟩
  exact (not_le.1 (Nat.find_min hex hm)).le

theorem betaStar_nonneg (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (t : ℝ) (ℓ : Fin L) :
    0 ≤ arrivals n a t ℓ - n * betaStar S n a t ℓ := by
  obtain ⟨M, hM, hM'⟩ := exists_first hn ha t
  have h1 := n_mul_betaStar_le hn ha hM hM' ℓ
  have h2 : ∑ i ∈ Finset.range (nx S n a M ℓ - 1), (a i).2 ℓ ≤ arrivals n a t ℓ := by
    unfold arrivals
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_subset_range.2 (nx_sub_one_le_floor hn ha hM' ℓ)
    · intro i _ _; exact (ha i).2 ℓ
  linarith


/-- idle time up to `t` along the first `M` decisions -/
noncomputable def idle (S : Setting L) (n : ℕ) (a : ControlPath L) (t : ℝ) (M : ℕ) : ℝ := ∑ m ∈ Finset.range M, clip t (fr S n a m) (τ S n a m)

lemma idle_nonneg (S : Setting L) (n : ℕ) (a : ControlPath L) (t : ℝ) (M : ℕ) : 0 ≤ idle S n a t M :=
  Finset.sum_nonneg fun m _ => clip_nonneg (fr_le_τ S n a m)

lemma idle_mono (S : Setting L) (n : ℕ) (a : ControlPath L) {s t : ℝ} (hst : s ≤ t) (M : ℕ) : idle S n a s M ≤ idle S n a t M :=
  Finset.sum_le_sum fun m _ => clip_mono (fr_le_τ S n a m) hst

lemma sum_betaStar_eq_sub_idle (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} (ht : 0 ≤ t) {M : ℕ}
    (hM : t ≤ fr S n a M) : ∑ ℓ, betaStar S n a t ℓ = t - idle S n a t M := by
  rw [sum_betaStar hn ha (hM.trans (fr_le_τ S n a M))]
  have h := telescope (S := S) (n := n) (a := a) t M
  rw [Finset.sum_add_distrib] at h
  unfold idle
  have : clip t 0 (fr S n a M) = t := by
    unfold clip; rw [min_eq_right hM, min_eq_left ht, sub_zero]
  linarith

lemma exists_fr_ge (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (t : ℝ) : ∃ M, t ≤ fr S n a M := by
  obtain ⟨M, hM⟩ := exists_τ_gt hn ha t
  exact ⟨M + 1, hM.le.trans (τ_le_fr_succ hn ha M)⟩

lemma arrivals_nonneg (ha : a ∈ pathSpace S n) (s : ℝ) (ℓ : Fin L) : 0 ≤ arrivals n a s ℓ :=
  Finset.sum_nonneg fun i _ => (ha i).2 ℓ


/-! ### Lemma 5: the high-priority workload under `β*` -/

lemma first_le (ℓ : Fin L) : S.first ≤ ℓ := by
  show (S.first : ℕ) ≤ ℓ
  simp [Setting.first]

lemma τ_zero (hn : 1 ≤ n) : τ S n a 0 = 1 / n := by
  have h : τ S n a 0 = max (0 : ℝ) (Finset.univ.inf' ⟨S.first, Finset.mem_univ _⟩
      (fun _ : Fin L => ((1 : ℕ) : ℝ) / n)) := rfl
  rw [h]
  refine (max_eq_right (Finset.le_inf' _ _ fun _ _ => by positivity)).trans ?_
  refine le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ S.first) (by simp))
    (Finset.le_inf' _ _ fun _ _ => by simp)

lemma τ_pos (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : 0 < τ S n a m := by
  have h0 : 0 < τ S n a 0 := by rw [τ_zero hn]; have := npos hn; positivity
  exact h0.trans_le (τ_mono hn ha (Nat.zero_le m))

/-- at a reset decision (type 1 chosen, or the server was idle), every next high-priority job
arrives no earlier than the decision time -/
lemma reset_nx (hn : 1 ≤ n) {m : ℕ} (hP : ch S n a m = S.first ∨ fr S n a m < τ S n a m)
    (ℓ : Fin L) (hℓ : ℓ ≠ S.first) : (n : ℝ) * τ S n a m ≤ nx S n a m ℓ := by
  have hn' := npos hn
  suffices h : τ S n a m ≤ (nx S n a m ℓ : ℝ) / n by
    rwa [le_div_iff₀ hn', mul_comm] at h
  rcases hP with h | h
  · by_contra hc
    push Not at hc
    have := le_chosen S n a m ℓ hc.le
    rw [h] at this
    exact hℓ (le_antisymm this (first_le (S := S) ℓ))
  · have h2 : τ S n a m = Finset.univ.inf' ⟨S.first, Finset.mem_univ _⟩
        (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n) := by
      show max _ _ = _
      rcases le_total (fr S n a m) (Finset.univ.inf' ⟨S.first, Finset.mem_univ _⟩
        (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n)) with h3 | h3
      · exact max_eq_right h3
      · exfalso
        have : τ S n a m = fr S n a m := max_eq_left h3
        linarith
    rw [h2]
    exact Finset.inf'_le _ (Finset.mem_univ ℓ)


lemma full_clip (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {m m0 : ℕ} (hm : m < m0) {t : ℝ}
    (ht : τ S n a m0 ≤ t) :
    clip t (τ S n a m) (fr S n a (m + 1)) = fr S n a (m + 1) - τ S n a m := by
  have h1 := fr_succ_le_τ hn ha hm
  have h2 := τ_le_fr_succ hn ha m
  unfold clip
  rw [min_eq_left (h1.trans ht), min_eq_left ((h2.trans h1).trans ht)]

lemma nbeta_at (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m0 : ℕ) (ℓ : Fin L) :
    (n : ℝ) * betaStar S n a (τ S n a m0) ℓ =
      ∑ i ∈ Finset.range (nx S n a m0 ℓ - 1), (a i).2 ℓ := by
  rw [betaStar_eq_sum hn ha le_rfl ℓ, ← served_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  rw [full_clip hn ha hm.1 le_rfl]
  have hw := work_eq (S := S) (a := a) hn m
  rw [hm.2] at hw
  exact hw

lemma idle_eq (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {m0 M : ℕ} {t : ℝ}
    (ht : τ S n a m0 ≤ t) (hnr : ∀ m, m0 < m → m < M → fr S n a m = τ S n a m) :
    idle S n a t M = idle S n a (τ S n a m0) M := by
  unfold idle
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rcases le_or_gt m m0 with h | h
  · have h1 := τ_mono hn ha h
    have h2 := fr_le_τ S n a m
    unfold clip
    rw [min_eq_left (h1.trans ht), min_eq_left (h2.trans (h1.trans ht)), min_eq_left h1,
      min_eq_left (h2.trans h1)]
  · rw [hnr m h hm]
    unfold clip; ring

lemma first_diff (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {m0 M : ℕ} {t : ℝ}
    (ht : τ S n a m0 ≤ t) (htM : t ≤ τ S n a M) (hm0M : m0 < M)
    (hnf : ∀ m, m0 < m → m < M → ch S n a m ≠ S.first) :
    betaStar S n a t S.first - betaStar S n a (τ S n a m0) S.first ≤
      if ch S n a m0 = S.first then fr S n a (m0 + 1) - τ S n a m0 else 0 := by
  rw [betaStar_eq_sum hn ha htM, betaStar_eq_sum hn ha ((τ_mono hn ha hm0M.le)),
    ← Finset.sum_sub_distrib]
  have hsub : ∀ m ∈ (Finset.range M).filter (fun m => ch S n a m = S.first),
      clip t (τ S n a m) (fr S n a (m + 1)) - clip (τ S n a m0) (τ S n a m) (fr S n a (m + 1)) ≤
        if m = m0 then fr S n a (m0 + 1) - τ S n a m0 else 0 := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    rcases lt_trichotomy m m0 with h | h | h
    · rw [full_clip hn ha h ht, full_clip hn ha h le_rfl, if_neg h.ne]; simp
    · subst h
      rw [if_pos rfl]
      unfold clip
      have h2 := τ_le_fr_succ hn ha m
      rw [min_eq_left (le_refl (τ S n a m)), min_eq_left ht, min_eq_right h2]
      have := min_le_left (fr S n a (m + 1)) t
      linarith
    · exact absurd hm.2 (hnf m h hm.1)
  refine (Finset.sum_le_sum hsub).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with h1 h2 h2
  · exact le_rfl
  · simp only [Finset.mem_filter, Finset.mem_range] at h1; exact absurd h1.2 h2
  · simp only [Finset.mem_filter, Finset.mem_range, not_and] at h1
    exact absurd (h1 hm0M) (not_not.2 h2)
  · exact le_rfl


lemma idle_nx {m : ℕ} (h : fr S n a m < τ S n a m) (hn : 1 ≤ n) (ℓ : Fin L) :
    (n : ℝ) * τ S n a m ≤ nx S n a m ℓ := by
  have hn' := npos hn
  suffices h' : τ S n a m ≤ (nx S n a m ℓ : ℝ) / n by
    rwa [le_div_iff₀ hn', mul_comm] at h'
  have h2 : τ S n a m = Finset.univ.inf' ⟨S.first, Finset.mem_univ _⟩
      (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n) := by
    show max _ _ = _
    rcases le_total (fr S n a m) (Finset.univ.inf' ⟨S.first, Finset.mem_univ _⟩
      (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n)) with h3 | h3
    · exact max_eq_right h3
    · exfalso
      have : τ S n a m = fr S n a m := max_eq_left h3
      linarith
  rw [h2]
  exact Finset.inf'_le _ (Finset.mem_univ ℓ)

lemma sum_high (f : Fin L → ℝ) :
    ∑ ℓ, f ℓ = f S.first + ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), f ℓ := by
  rw [Finset.filter_ne' Finset.univ S.first, Finset.add_sum_erase _ _ (Finset.mem_univ _)]

/-- **Pathwise bound for the high-priority workload under `β*`** (proof of Lemma 5): there are
`j ≤ ⌊nt⌋` and `i ≤ ⌊nt⌋` with
`Σ_{ℓ ≥ 2} W^ℓ_t ≤ Σ_{ℓ ≥ 2} Σ_{j < k ≤ ⌊nt⌋} J^ℓ_k - (⌊nt⌋ - j) + 1 + J^1_{i+1}`. -/
theorem high_bound (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ j i : ℕ, j ≤ ⌊(n : ℝ) * t⌋₊ ∧ i ≤ ⌊(n : ℝ) * t⌋₊ ∧
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
          (arrivals n a t ℓ - n * betaStar S n a t ℓ) ≤
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
            ∑ k ∈ Finset.Ico j ⌊(n : ℝ) * t⌋₊, (a k).2 ℓ
          - ((⌊(n : ℝ) * t⌋₊ : ℝ) - j) + 1 + (a i).2 S.first := by
  classical
  have hn' := npos hn
  set N := ⌊(n : ℝ) * t⌋₊ with hN
  set H := Finset.univ.filter (fun ℓ : Fin L => ℓ ≠ S.first) with hH
  have hJ : ∀ i ℓ, 0 ≤ (a i).2 ℓ := fun i ℓ => (ha i).2 ℓ
  have hex := exists_τ_gt hn ha t
  set M := Nat.find hex with hMdef
  have hM : t < τ S n a M := Nat.find_spec hex
  have hM' : ∀ m < M, τ S n a m ≤ t := fun m hm => not_lt.1 (Nat.find_min hex hm)
  have harr : ∀ ℓ, arrivals n a t ℓ = ∑ i ∈ Finset.range N, (a i).2 ℓ := fun ℓ => rfl
  by_cases hA : fr S n a M ≤ t
  · -- the server is idle at `t`: every arrived job has been served
    refine ⟨N, 0, le_rfl, Nat.zero_le _, ?_⟩
    have hzero : ∀ ℓ, arrivals n a t ℓ - n * betaStar S n a t ℓ = 0 := by
      intro ℓ
      have hb : (n : ℝ) * betaStar S n a t ℓ =
          ∑ i ∈ Finset.range (nx S n a M ℓ - 1), (a i).2 ℓ := by
        rw [betaStar_eq_sum hn ha hM.le ℓ, ← served_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        have h1 : fr S n a (m + 1) ≤ t := (fr_mono hn ha (by omega : m + 1 ≤ M)).trans hA
        have h2 := τ_le_fr_succ hn ha m
        unfold clip
        rw [min_eq_left h1, min_eq_left (h2.trans h1)]
        have hw := work_eq (S := S) (a := a) hn m
        rw [hm.2] at hw
        exact hw
      have hnx : nx S n a M ℓ - 1 = N := by
        apply le_antisymm (nx_sub_one_le_floor hn ha hM' ℓ)
        have h1 := idle_nx (lt_of_le_of_lt hA hM) hn ℓ
        have h2 : (N : ℝ) < nx S n a M ℓ := by
          have := Nat.floor_le (show 0 ≤ (n : ℝ) * t by positivity)
          nlinarith
        have : N < nx S n a M ℓ := by exact_mod_cast h2
        omega
      rw [harr, hb, hnx, sub_self]
    rw [Finset.sum_congr rfl fun ℓ _ => hzero ℓ, Finset.sum_const_zero]
    simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_const_zero, sub_self]
    linarith [hJ 0 S.first]
  push Not at hA
  have hM1 : 1 ≤ M := by
    by_contra h
    have : M = 0 := by omega
    rw [this, fr_zero] at hA
    linarith
  -- the last reset decision before `t`
  let P : ℕ → Prop := fun m => ch S n a m = S.first ∨ fr S n a m < τ S n a m
  have hP0 : P 0 := Or.inr (by rw [fr_zero, τ_zero hn]; positivity)
  set m0 := Nat.findGreatest P (M - 1) with hm0
  have hPm0 : P m0 := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  have hm0le : m0 ≤ M - 1 := Nat.findGreatest_le _
  have hnot : ∀ m, m0 < m → m < M → ¬ P m := fun m h1 h2 =>
    Nat.findGreatest_is_greatest h1 (by omega)
  have hnr : ∀ m, m0 < m → m < M → fr S n a m = τ S n a m := fun m h1 h2 => by
    have := hnot m h1 h2
    simp only [P, not_or, not_lt] at this
    exact le_antisymm (fr_le_τ S n a m) this.2
  have hnf : ∀ m, m0 < m → m < M → ch S n a m ≠ S.first := fun m h1 h2 => by
    have := hnot m h1 h2
    simp only [P, not_or] at this
    exact this.1
  have hm0M : m0 < M := by omega
  have ht0 : τ S n a m0 ≤ t := hM' m0 hm0M
  have hτ0 : 0 < τ S n a m0 := τ_pos hn ha m0
  -- total effort and type-1 effort over `[τ_{m0}, t]`
  have htot : ∑ ℓ, betaStar S n a t ℓ - ∑ ℓ, betaStar S n a (τ S n a m0) ℓ =
      t - τ S n a m0 := by
    rw [sum_betaStar_eq_sub_idle hn ha ht hA.le,
      sum_betaStar_eq_sub_idle hn ha hτ0.le (ht0.trans hA.le), idle_eq hn ha ht0 hnr]
    ring
  have hfirst := first_diff hn ha ht0 hM.le hm0M hnf
  rw [sum_high (S := S) (fun ℓ => betaStar S n a t ℓ),
    sum_high (S := S) (fun ℓ => betaStar S n a (τ S n a m0) ℓ)] at htot
  -- the type-1 job at the reset
  obtain ⟨i, hiN, hJ1⟩ : ∃ i, i ≤ N ∧ (n : ℝ) * (if ch S n a m0 = S.first then
      fr S n a (m0 + 1) - τ S n a m0 else 0) ≤ (a i).2 S.first := by
    split_ifs with hc
    · refine ⟨nx S n a m0 S.first - 1, ?_, ?_⟩
      · apply Nat.le_floor
        have h1 := nx_sub_one_le hn ha m0 S.first
        have hp := nx_pos (S := S) (n := n) (a := a) m0 S.first
        rw [Nat.cast_sub hp, Nat.cast_one]
        nlinarith
      · have hw := work_eq (S := S) (a := a) hn m0
        rw [hc] at hw
        rw [hw]; exact le_rfl
    · exact ⟨0, Nat.zero_le _, by rw [mul_zero]; exact hJ 0 S.first⟩
  -- the high-priority jobs served before the reset
  set j := ⌈(n : ℝ) * τ S n a m0⌉₊ - 1 with hj
  have hceil1 : 1 ≤ ⌈(n : ℝ) * τ S n a m0⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hjN : j ≤ N := by
    apply Nat.le_floor
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * τ S n a m0 by positivity)
    rw [hj, Nat.cast_sub hceil1, Nat.cast_one]
    nlinarith
  have hjnx : ∀ ℓ ∈ H, j ≤ nx S n a m0 ℓ - 1 := by
    intro ℓ hℓ
    have hℓ' : ℓ ≠ S.first := (Finset.mem_filter.1 hℓ).2
    have h1 := reset_nx hn hPm0 ℓ hℓ'
    have : ⌈(n : ℝ) * τ S n a m0⌉₊ ≤ nx S n a m0 ℓ := Nat.ceil_le.2 h1
    omega
  have hserved : ∀ ℓ ∈ H, ∑ i ∈ Finset.range N, (a i).2 ℓ -
      ∑ i ∈ Finset.range (nx S n a m0 ℓ - 1), (a i).2 ℓ ≤ ∑ k ∈ Finset.Ico j N, (a k).2 ℓ := by
    intro ℓ hℓ
    have e1 : ∑ i ∈ Finset.range N, (a i).2 ℓ =
        ∑ i ∈ Finset.range j, (a i).2 ℓ + ∑ k ∈ Finset.Ico j N, (a k).2 ℓ := by
      rw [Finset.sum_range_add_sum_Ico _ hjN]
    have e2 : ∑ i ∈ Finset.range j, (a i).2 ℓ ≤ ∑ i ∈ Finset.range (nx S n a m0 ℓ - 1), (a i).2 ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (hjnx ℓ hℓ))
        (fun i _ _ => hJ i ℓ)
    linarith
  have hlen : (N : ℝ) - j - 1 ≤ n * (t - τ S n a m0) := by
    have h1 := Nat.floor_le (show 0 ≤ (n : ℝ) * t by positivity)
    have h2 := Nat.le_ceil ((n : ℝ) * τ S n a m0)
    have h3 : (j : ℝ) + 1 = ⌈(n : ℝ) * τ S n a m0⌉₊ := by
      rw [hj, Nat.cast_sub hceil1, Nat.cast_one]; ring
    nlinarith
  refine ⟨j, i, hjN, hiN, ?_⟩
  have hbeta : ∀ ℓ ∈ H, (n : ℝ) * betaStar S n a (τ S n a m0) ℓ =
      ∑ i ∈ Finset.range (nx S n a m0 ℓ - 1), (a i).2 ℓ := fun ℓ _ => nbeta_at hn ha m0 ℓ
  have key : (n : ℝ) * ∑ ℓ ∈ H, betaStar S n a t ℓ ≥
      ∑ ℓ ∈ H, ∑ i ∈ Finset.range (nx S n a m0 ℓ - 1), (a i).2 ℓ + n * (t - τ S n a m0)
        - (a i).2 S.first := by
    have e : (n : ℝ) * ∑ ℓ ∈ H, betaStar S n a t ℓ = (n : ℝ) * ∑ ℓ ∈ H, betaStar S n a (τ S n a m0) ℓ
        + n * ((t - τ S n a m0) - (betaStar S n a t S.first -
          betaStar S n a (τ S n a m0) S.first)) := by
      rw [← htot]; ring
    rw [e, Finset.mul_sum, Finset.sum_congr rfl hbeta]
    have := mul_le_mul_of_nonneg_left hfirst hn'.le
    nlinarith
  have hsum : ∑ ℓ ∈ H, (arrivals n a t ℓ - n * betaStar S n a t ℓ) =
      ∑ ℓ ∈ H, ∑ i ∈ Finset.range N, (a i).2 ℓ - n * ∑ ℓ ∈ H, betaStar S n a t ℓ := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; rfl
  rw [hsum]
  have hs2 : ∑ ℓ ∈ H, ∑ i ∈ Finset.range N, (a i).2 ℓ -
      ∑ ℓ ∈ H, ∑ i ∈ Finset.range (nx S n a m0 ℓ - 1), (a i).2 ℓ ≤
        ∑ ℓ ∈ H, ∑ k ∈ Finset.Ico j N, (a k).2 ℓ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum hserved
  linarith

end PrioCore5
end HighUncertHT.Game

open HighUncertHT.Game HighUncertHT.Game.PrioCore5 in
theorem solution {L : ℕ} (S : Setting L) (n : ℕ) (hn : 1 ≤ n)
    (a : ControlPath L) (ha : a ∈ pathSpace S n) (t : ℝ) (ht : 0 ≤ t) :
    ∃ j i : ℕ, j ≤ ⌊(n : ℝ) * t⌋₊ ∧ i ≤ ⌊(n : ℝ) * t⌋₊ ∧
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), workload n a (betaStar S n a) t ℓ ≤
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
            ∑ k ∈ Finset.Ico j ⌊(n : ℝ) * t⌋₊, (a k).2 ℓ
          - ((⌊(n : ℝ) * t⌋₊ : ℝ) - j) + 1 + (a i).2 S.first :=
  high_bound hn ha ht
