-- Prove2me | solution 1 for ArbSlowFP.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:14:11.250957+00:00
-- url     : https://prove2.me/submissions/aabe4a09-eb45-480c-9fea-2cc44ef21912
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0a.hex_bc.Def_ArbSlowFP_IsFPRun
import Definitions.hex_73.hex_57.Def_ArbSlowFP_ValidFrom
import Definitions.hex_58.hex_45.Def_ArbSlowFP_setupGame
import Definitions.hex_11.hex_8b.Def_ArbSlowFP_IsClock
import Theorems.hex_66.hex_6d.Thm_ArbSlowFP_proposition_4_4
import Theorems.hex_4c.hex_15.Thm_ArbSlowFP_lemma_4_6
import Theorems.hex_79.hex_03.Thm_ArbSlowFP_lemma_4_7
import Theorems.hex_79.hex_bc.Thm_ArbSlowFP_lemma_4_8

section
open Matrix

namespace ArbSlowFP.Dev.L47

theorem countVec_eq {α : Type*} [DecidableEq α] (q : ℕ → α) (n : ℕ) (b : α) :
    countVec q n b = ∑ s ∈ Finset.range n, if q s = b then (1 : ℝ) else 0 := by
  classical
  simp [countVec, Finset.sum_boole]
  congr

theorem mulVec_countVec {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (q : ℕ → α)
    (n : ℕ) (y : α) : (B *ᵥ countVec q n) y = ∑ s ∈ Finset.range n, B y (q s) := by
  simp only [Matrix.mulVec, dotProduct, countVec_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp

theorem procScore_eq {ι : Type*} (A : Matrix ι ι ℚ) (g : ι → ℚ) (w : ℕ → ι) (t : ℕ) (x : ι) :
    procScore A g w t x = g x + ∑ s ∈ Finset.range t, A x (w s) := by
  induction t with
  | zero => simp [procScore, scoreAfter]
  | succ t ih =>
    have : procScore A g w (t + 1) = play A (procScore A g w t) (w t) := by
      simp [procScore, scoreAfter, List.range_succ, List.foldl_append]
    rw [this, Finset.sum_range_succ]
    simp only [play, ih]; ring

theorem tmulVec_countVec {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ) (q : ℕ → α)
    (n : ℕ) (y : α) : (Bᵀ *ᵥ countVec q n) y = ∑ s ∈ Finset.range n, B (q s) y := by
  rw [mulVec_countVec]; simp

section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem setup_skew (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (g : ι → ℚ) (x y : Option ι) :
    setupGame A g x y = - setupGame A g y x := by
  have hA' : ∀ i j, A i j = - A j i := by
    intro i j; have := congrFun (congrFun hA j) i; simpa using this
  cases x <;> cases y
  · simp [setupGame]
  · simp [setupGame]
  · simp [setupGame]
  · simpa [setupGame] using hA' _ _

theorem minEntry_le (g : ι → ℚ) (x : ι) : minEntry g ≤ g x :=
  Finset.inf'_le _ (Finset.mem_univ x)

theorem mono_step (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (g : ι → ℚ) (w : ℕ → ι)
    (hw : ∀ t, IsUniqueMax (procScore A g w t) (w t)) (t : ℕ) :
    procScore A g w t (w t) ≤ procScore A g w (t + 1) (w (t + 1)) := by
  have hA' : ∀ i j, A i j = - A j i := by
    intro i j; have := congrFun (congrFun hA j) i; simpa using this
  have hAa : A (w t) (w t) = 0 := by have := hA' (w t) (w t); linarith
  have hstep : procScore A g w (t + 1) (w t) = procScore A g w t (w t) := by
    rw [procScore_eq, procScore_eq, Finset.sum_range_succ, hAa]; ring
  by_cases h : w t = w (t + 1)
  · rw [← h] at *; rw [hstep, ← h]
  · have := hw (t + 1) (w t) h
    rw [hstep] at this; exact this.le

theorem mono (A : Matrix ι ι ℚ) (hA : Aᵀ = -A) (g : ι → ℚ) (w : ℕ → ι)
    (hw : ∀ t, IsUniqueMax (procScore A g w t) (w t)) (t : ℕ) :
    g (w 0) ≤ procScore A g w t (w t) := by
  induction t with
  | zero => simp [procScore_eq]
  | succ t ih => exact ih.trans (mono_step A hA g w hw t)

end

end ArbSlowFP.Dev.L47

namespace ArbSlowFP

end ArbSlowFP
end

section
open Matrix

namespace ArbSlowFP.Dev.T11

/-- Transport of fictitious-play runs along a relabelling of the actions. -/
theorem isFPRun_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℝ) (e : α ≃ β) (i j : ℕ → β) :
    IsFPRun (B.submatrix e.symm e.symm) i j ↔ IsFPRun B (fun t => e.symm (i t)) (fun t => e.symm (j t)) := by
  have hrow : ∀ (q : ℕ → β) (n : ℕ) (a : β),
      ((B.submatrix e.symm e.symm) *ᵥ countVec q n) a = (B *ᵥ countVec (fun t => e.symm (q t)) n) (e.symm a) := by
    intro q n a
    rw [Dev.L47.mulVec_countVec, Dev.L47.mulVec_countVec]; rfl
  have hcol : ∀ (q : ℕ → β) (n : ℕ) (a : β),
      ((B.submatrix e.symm e.symm)ᵀ *ᵥ countVec q n) a = (Bᵀ *ᵥ countVec (fun t => e.symm (q t)) n) (e.symm a) := by
    intro q n a
    rw [Dev.L47.tmulVec_countVec, Dev.L47.tmulVec_countVec]; rfl
  unfold IsFPRun
  refine forall_congr' fun t => and_congr ?_ ?_
  · simp only [rowBR, Set.mem_setOf_eq]
    constructor
    · intro h a'
      have := h (e a'); rw [hrow, hrow] at this; simpa using this
    · intro h a'
      rw [hrow, hrow]; exact h _
  · simp only [colBR, Set.mem_setOf_eq]
    constructor
    · intro h a'
      have := h (e a'); rw [hcol, hcol] at this; simpa using this
    · intro h a'
      rw [hcol, hcol]; exact h _

theorem mem_rowBR_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℝ) (e : α ≃ β) (q : ℕ → β) (n : ℕ) (a : β) :
    a ∈ rowBR (B.submatrix e.symm e.symm) (countVec q n) ↔
      e.symm a ∈ rowBR B (countVec (fun t => e.symm (q t)) n) := by
  have hrow : ∀ (a : β),
      ((B.submatrix e.symm e.symm) *ᵥ countVec q n) a = (B *ᵥ countVec (fun t => e.symm (q t)) n) (e.symm a) := by
    intro a
    rw [Dev.L47.mulVec_countVec, Dev.L47.mulVec_countVec]; rfl
  simp only [rowBR, Set.mem_setOf_eq]
  constructor
  · intro h a'
    have := h (e a'); rw [hrow, hrow] at this; simpa using this
  · intro h a'
    rw [hrow, hrow]; exact h _

theorem mem_colBR_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℝ) (e : α ≃ β) (q : ℕ → β) (n : ℕ) (a : β) :
    a ∈ colBR (B.submatrix e.symm e.symm) (countVec q n) ↔
      e.symm a ∈ colBR B (countVec (fun t => e.symm (q t)) n) := by
  have hcol : ∀ (a : β),
      ((B.submatrix e.symm e.symm)ᵀ *ᵥ countVec q n) a = (Bᵀ *ᵥ countVec (fun t => e.symm (q t)) n) (e.symm a) := by
    intro a
    rw [Dev.L47.tmulVec_countVec, Dev.L47.tmulVec_countVec]; rfl
  simp only [colBR, Set.mem_setOf_eq]
  constructor
  · intro h a'
    have := h (e a'); rw [hcol, hcol] at this; simpa using this
  · intro h a'
    rw [hcol, hcol]; exact h _

theorem procScore_succ {ι : Type*} (A : Matrix ι ι ℚ) (g : ι → ℚ) (w : ℕ → ι) (t : ℕ) :
    procScore A g w (t + 1) = play A (procScore A g w t) (w t) := by
  simp [procScore, scoreAfter, List.range_succ, List.foldl_append]

theorem exists_priority_max {ι : Type*} [Fintype ι] [Nonempty ι] (rank : ι → ℕ) (u : ι → ℚ) :
    ∃ a, IsPriorityMax rank u a := by
  classical
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset ι) u Finset.univ_nonempty
  let S : Finset ι := Finset.univ.filter fun i => ∀ j, u j ≤ u i
  have hS : S.Nonempty := ⟨m, by simp [S, hm _ (Finset.mem_univ _)]⟩
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image S rank hS
  have ha : ∀ j, u j ≤ u a := by simpa [S] using haS
  refine ⟨a, ha, fun i hi => hmin i ?_⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  intro j; rw [hi]; exact ha j

theorem exists_priority_run {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℚ) (rank : ι → ℕ)
    (f : ι → ℚ) : ∃ w : ℕ → ι, IsPriorityRun A rank f w := by
  classical
  choose pick hpick using exists_priority_max (ι := ι) rank
  let σ : ℕ → (ι → ℚ) := fun n => Nat.rec f (fun _ u => play A u (pick u)) n
  have hσ : ∀ n, σ (n + 1) = play A (σ n) (pick (σ n)) := fun n => rfl
  refine ⟨fun t => pick (σ t), ?_⟩
  have key : ∀ t, procScore A f (fun t => pick (σ t)) t = σ t := by
    intro t
    induction t with
    | zero => simp [procScore, scoreAfter, σ]
    | succ t ih => rw [procScore_succ, ih, hσ]
  intro t
  rw [key]; exact hpick _

end ArbSlowFP.Dev.T11
end

section
open Matrix

namespace ArbSlowFP.Dev.T11

theorem gap_skew {α : Type*} [Fintype α] [Nonempty α] (B : Matrix α α ℝ) (hB : Bᵀ = -B)
    (v : α → ℝ) : gap B v v = 2 * ⨆ i, (B *ᵥ v) i := by
  have h1 : ⨅ j, (Bᵀ *ᵥ v) j = -⨆ i, (B *ᵥ v) i := by
    rw [hB]
    simp only [Matrix.neg_mulVec, Pi.neg_apply]
    obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := fun i => (B *ᵥ v) i)
    apply le_antisymm
    · calc ⨅ j, -(B *ᵥ v) j ≤ -(B *ᵥ v) j0 := ciInf_le (Finite.bddBelow_range _) j0
        _ = -⨆ i, (B *ᵥ v) i := by rw [← hj0]
    · exact le_ciInf fun j => neg_le_neg (le_ciSup (Finite.bddAbove_range _) j)
  unfold gap
  rw [h1]; ring

theorem gap_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℝ) (e : α ≃ β) (i j : ℕ → β) (t : ℕ) :
    gap (B.submatrix e.symm e.symm) (empirical i t) (empirical j t) =
      gap B (empirical (fun s => e.symm (i s)) t) (empirical (fun s => e.symm (j s)) t) := by
  have hrow : ∀ (q : ℕ → β) (a : β),
      ((B.submatrix e.symm e.symm) *ᵥ empirical q t) a =
        (B *ᵥ empirical (fun s => e.symm (q s)) t) (e.symm a) := by
    intro q a
    have h1 : empirical q t = (1 / (t : ℝ)) • countVec q t := by
      ext b; simp [empirical, div_eq_inv_mul]
    have h2 : empirical (fun s => e.symm (q s)) t = (1 / (t : ℝ)) • countVec (fun s => e.symm (q s)) t := by
      ext b; simp [empirical, div_eq_inv_mul]
    rw [h1, h2, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Dev.L47.mulVec_countVec, Dev.L47.mulVec_countVec]; rfl
  have hcol : ∀ (q : ℕ → β) (a : β),
      ((B.submatrix e.symm e.symm)ᵀ *ᵥ empirical q t) a =
        (Bᵀ *ᵥ empirical (fun s => e.symm (q s)) t) (e.symm a) := by
    intro q a
    have h1 : empirical q t = (1 / (t : ℝ)) • countVec q t := by
      ext b; simp [empirical, div_eq_inv_mul]
    have h2 : empirical (fun s => e.symm (q s)) t = (1 / (t : ℝ)) • countVec (fun s => e.symm (q s)) t := by
      ext b; simp [empirical, div_eq_inv_mul]
    rw [h1, h2, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Dev.L47.tmulVec_countVec, Dev.L47.tmulVec_countVec]; rfl
  unfold gap
  congr 1
  · calc ⨆ a, ((B.submatrix e.symm e.symm) *ᵥ empirical j t) a
        = ⨆ a, (B *ᵥ empirical (fun s => e.symm (j s)) t) (e.symm a) := by simp_rw [hrow]
      _ = _ := e.symm.iSup_comp (g := fun b => (B *ᵥ empirical (fun s => e.symm (j s)) t) b)
  · calc ⨅ a, ((B.submatrix e.symm e.symm)ᵀ *ᵥ empirical i t) a
        = ⨅ a, (Bᵀ *ᵥ empirical (fun s => e.symm (i s)) t) (e.symm a) := by simp_rw [hcol]
      _ = _ := e.symm.iInf_comp (g := fun b => (Bᵀ *ᵥ empirical (fun s => e.symm (i s)) t) b)

end ArbSlowFP.Dev.T11
end

section
open Filter Topology

namespace ArbSlowFP.Dev.T11

theorem theta_bounds (G : ℕ → ℝ) (ck κ : ℝ) (hck : 0 < ck) (hκ : 0 < κ)
    (hP : ∀ t : ℕ, 1 ≤ t → 2 / (t : ℝ) ≤ G t)
    (hlim : Tendsto (fun t : ℕ => G t / (ck * (t : ℝ) ^ (-(1 / κ)))) atTop (𝓝 1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      c * (t : ℝ) ^ (-(1 / κ)) ≤ G t ∧ G t ≤ C * (t : ℝ) ^ (-(1 / κ)) := by
  have hev := hlim.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  set T0 := max T 1 with hT0
  have hT0pos : (1 : ℝ) ≤ T0 := by exact_mod_cast le_max_right T 1
  have hGnn : ∀ s : ℕ, 0 ≤ G s * (s : ℝ) ^ (1 / κ) := by
    intro s
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have h0 : (0 : ℝ) ^ (1 / κ) = 0 := Real.zero_rpow (by positivity)
      rw [Nat.cast_zero, h0]; simp
    · have : (0 : ℝ) ≤ G s := by
        have h1 := hP s hs
        have h2 : (0 : ℝ) < 2 / (s : ℝ) := by positivity
        linarith
      positivity
  set S := ∑ s ∈ Finset.range T0, G s * (s : ℝ) ^ (1 / κ) with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun s _ => hGnn s
  refine ⟨min (ck / 2) (2 / T0), 2 * ck + S, lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro t ht
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hp : (0 : ℝ) < (t : ℝ) ^ (-(1 / κ)) := Real.rpow_pos_of_pos htpos _
  by_cases hbig : T0 ≤ t
  · have hr := hT t (le_trans (le_max_left T 1) hbig)
    have hden : 0 < ck * (t : ℝ) ^ (-(1 / κ)) := by positivity
    have hG : G t = (G t / (ck * (t : ℝ) ^ (-(1 / κ)))) * (ck * (t : ℝ) ^ (-(1 / κ))) := by
      field_simp
    constructor
    · calc min (ck / 2) (2 / T0) * (t : ℝ) ^ (-(1 / κ)) ≤ (ck / 2) * (t : ℝ) ^ (-(1 / κ)) := by
            gcongr; exact min_le_left _ _
        _ ≤ G t := by
            rw [hG]; nlinarith [hr.1, hden]
    · calc G t ≤ 2 * (ck * (t : ℝ) ^ (-(1 / κ))) := by rw [hG]; nlinarith [hr.2, hden]
        _ ≤ (2 * ck + S) * (t : ℝ) ^ (-(1 / κ)) := by nlinarith [hp, hSnn]
  · have hlt : t < T0 := not_le.mp hbig
    have hle1 : (t : ℝ) ^ (-(1 / κ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ht) (by
        have : 0 < 1 / κ := by positivity
        linarith)
    constructor
    · have h2 := hP t ht
      have htT : (t : ℝ) ≤ T0 := by exact_mod_cast hlt.le
      have : 2 / (T0 : ℝ) ≤ 2 / t := by
        apply div_le_div_of_nonneg_left (by norm_num) htpos htT
      calc min (ck / 2) (2 / T0) * (t : ℝ) ^ (-(1 / κ)) ≤ (2 / T0) * 1 := by
            apply mul_le_mul (min_le_right _ _) hle1 hp.le (by positivity)
        _ ≤ G t := by linarith
    · have hterm : G t * (t : ℝ) ^ (1 / κ) ≤ S :=
        Finset.single_le_sum (f := fun s => G s * (s : ℝ) ^ (1 / κ)) (fun s _ => hGnn s)
          (Finset.mem_range.mpr hlt)
      have hq : (0 : ℝ) < (t : ℝ) ^ (1 / κ) := Real.rpow_pos_of_pos htpos _
      have hmul : (t : ℝ) ^ (1 / κ) * (t : ℝ) ^ (-(1 / κ)) = 1 := by
        rw [← Real.rpow_add htpos]; simp
      calc G t = G t * (t : ℝ) ^ (1 / κ) * (t : ℝ) ^ (-(1 / κ)) := by
            rw [mul_assoc, hmul, mul_one]
        _ ≤ S * (t : ℝ) ^ (-(1 / κ)) := by gcongr
        _ ≤ (2 * ck + S) * (t : ℝ) ^ (-(1 / κ)) := by nlinarith [hp, hck]

end ArbSlowFP.Dev.T11
end

section
open Matrix Filter Topology

namespace ArbSlowFP

theorem chk_theorem_1_1 (k : ℕ) (hk : 2 ≤ k) :
    ∃ (A : Matrix (Fin ((k + 1) ^ 2 - 5)) (Fin ((k + 1) ^ 2 - 5)) ℚ) (ω : Fin ((k + 1) ^ 2 - 5)),
      Aᵀ = -A ∧
      (∃ i j, IsFPRun (toReal A) i j ∧ i 0 = ω ∧ j 0 = ω) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ i j, IsFPRun (toReal A) i j → i 0 = ω → j 0 = ω →
          (∀ t, 1 ≤ t → ∃ a, rowBR (toReal A) (countVec j t) = {a} ∧
            colBR (toReal A) (countVec i t) = {a}) ∧
          (∀ t, countVec i t = countVec j t) ∧
          (∀ t : ℕ, 1 ≤ t →
            c * (t : ℝ) ^ (-(1 / (k : ℝ))) ≤ gap (toReal A) (empirical i t) (empirical j t) ∧
            gap (toReal A) (empirical i t) (empirical j t) ≤
              C * (t : ℝ) ^ (-(1 / (k : ℝ)))) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨d, -, hcl, hcard, -, -⟩ := proposition_4_4
  have hc : IsClock (d j) := hcl j
  obtain ⟨w, hw⟩ := Dev.T11.exists_priority_run (d j).A (d j).rank ((d j).r (d j).Q)
  obtain ⟨β, hβ⟩ := lemma_4_6 (d j).A hc.skew ((d j).r (d j).Q) (d j).rank hc.rank_inj
  have hwu := hβ w hw
  obtain ⟨-, -, hckpos0, hlim0⟩ := lemma_4_8 (d j) hc (d j).Q le_rfl β w hw hwu _ rfl
  obtain ⟨ck, hckpos, hlim⟩ : ∃ ck : ℝ, 0 < ck ∧ ∀ i j' : ℕ → Option (FamAct j),
      IsFPRun (toReal (setupGame (d j).A ((d j).r (d j).Q + β))) i j' → i 0 = none → j' 0 = none →
      Tendsto (fun t : ℕ =>
          gap (toReal (setupGame (d j).A ((d j).r (d j).Q + β))) (empirical i t) (empirical j' t) /
            (ck * (t : ℝ) ^ (-(1 / ((j + 2 : ℕ) : ℝ))))) atTop (𝓝 1) := ⟨_, hckpos0, hlim0⟩
  set g : FamAct j → ℚ := (d j).r (d j).Q + β with hg
  obtain ⟨⟨qi, qj, hrun, hqi0, hqj0⟩, huniq⟩ := lemma_4_7 (d j).A hc.skew g w hwu
  have hqq : qj = qi := by
    funext t
    cases t with
    | zero => rw [hqi0, hqj0]
    | succ t => rw [(huniq qi qj hrun hqi0 hqj0 t).2.1, (huniq qi qj hrun hqi0 hqj0 t).1]
  subst hqq
  -- every run is the canonical one
  have hcanon : ∀ i i' : ℕ → Option (FamAct j),
      IsFPRun (toReal (setupGame (d j).A g)) i i' → i 0 = none → i' 0 = none →
      i = qj ∧ i' = qj := by
    intro i i' hr h0 h0'
    have hh := huniq i i' hr h0 h0'
    have h1 : i = qj := by
      funext t; cases t with
      | zero => rw [h0, hqi0]
      | succ t => rw [(hh t).1, (huniq qj qj hrun hqi0 hqi0 t).1]
    have h2 : i' = qj := by
      funext t; cases t with
      | zero => rw [h0', hqi0]
      | succ t => rw [(hh t).2.1, (huniq qj qj hrun hqi0 hqi0 t).1]
    exact ⟨h1, h2⟩
  -- the card and the relabelling
  have hcard' : Fintype.card (Option (FamAct j)) = (j + 2 + 1) ^ 2 - 5 := by
    rw [Fintype.card_option, hcard j]
    have h6 : 6 ≤ (j + 3) ^ 2 := by nlinarith
    have : (j + 2 + 1) ^ 2 = (j + 3) ^ 2 := by ring
    omega
  let e : Option (FamAct j) ≃ Fin ((j + 2 + 1) ^ 2 - 5) := Fintype.equivFinOfCardEq hcard'
  refine ⟨(setupGame (d j).A g).submatrix e.symm e.symm, e none, ?_, ?_, ?_⟩
  · ext a b
    have := Dev.L47.setup_skew (d j).A hc.skew g (e.symm b) (e.symm a)
    simpa using this
  · refine ⟨fun t => e (qj t), fun t => e (qj t), ?_, by simp [hqi0], by simp [hqi0]⟩
    exact (Dev.T11.isFPRun_reindex (toReal (setupGame (d j).A g)) e _ _).mpr
      (by simpa [Equiv.symm_apply_apply] using hrun)
  · set B := toReal (setupGame (d j).A g) with hB
    have hBskew : Bᵀ = -B := by
      ext x y
      have := Dev.L47.setup_skew (d j).A hc.skew g y x
      simp only [hB, toReal, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply, this]
      push_cast; ring
    have hP : ∀ t : ℕ, 1 ≤ t → 2 / (t : ℝ) ≤ gap B (empirical qj t) (empirical qj t) := by
      intro t ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [Dev.T11.gap_skew B hBskew]
      have hsc := (huniq qj qj hrun hqi0 hqi0 s).2.2.2.2 (w s)
      have hmono := Dev.L47.mono (d j).A hc.skew g w hwu s
      have hmin := Dev.L47.minEntry_le g (w 0)
      have h1 : (1 : ℚ) ≤ procScore (d j).A g w s (w s) + (1 - minEntry g) := by linarith
      have h1' : (1 : ℝ) ≤ (B *ᵥ countVec qj (s + 1)) (some (w s)) := by
        rw [hsc]; exact_mod_cast h1
      have hemp : empirical qj (s + 1) = (1 / ((s + 1 : ℕ) : ℝ)) • countVec qj (s + 1) := by
        ext b; simp [empirical, div_eq_inv_mul]
      have hval : (B *ᵥ empirical qj (s + 1)) (some (w s)) =
          (1 / ((s + 1 : ℕ) : ℝ)) * (B *ᵥ countVec qj (s + 1)) (some (w s)) := by
        rw [hemp, Matrix.mulVec_smul]; simp
      have hle : (B *ᵥ empirical qj (s + 1)) (some (w s)) ≤ ⨆ i, (B *ᵥ empirical qj (s + 1)) i :=
        le_ciSup (Finite.bddAbove_range _) (some (w s))
      have hpos : (0 : ℝ) < 1 / ((s + 1 : ℕ) : ℝ) := by positivity
      have : 1 / ((s + 1 : ℕ) : ℝ) ≤ (B *ᵥ empirical qj (s + 1)) (some (w s)) := by
        rw [hval]; nlinarith
      calc 2 / ((s + 1 : ℕ) : ℝ) = 2 * (1 / ((s + 1 : ℕ) : ℝ)) := by ring
        _ ≤ 2 * ⨆ i, (B *ᵥ empirical qj (s + 1)) i := by linarith
    have hlimG := hlim qj qj hrun hqi0 hqi0
    have hκ : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    obtain ⟨c, C, hc0, hC0, hb⟩ := Dev.T11.theta_bounds (fun t => gap B (empirical qj t) (empirical qj t))
      ck _ hckpos hκ hP hlimG
    refine ⟨c, C, hc0, hC0, ?_⟩
    intro i i' hr h0 h0'
    have hr' := (Dev.T11.isFPRun_reindex B e i i').mp hr
    have h0e : (fun t => e.symm (i t)) 0 = none := by simp [h0]
    have h0e' : (fun t => e.symm (i' t)) 0 = none := by simp [h0']
    obtain ⟨hi, hi'⟩ := hcanon _ _ hr' h0e h0e'
    have hii : i = i' := by
      funext t
      have a1 : e.symm (i t) = qj t := congrFun hi t
      have a2 : e.symm (i' t) = qj t := congrFun hi' t
      exact e.symm.injective (a1.trans a2.symm)
    have hh := huniq _ _ hr' h0e h0e'
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine ⟨e (some (w s)), ?_, ?_⟩
      · ext x
        rw [Set.mem_singleton_iff]
        have := Dev.T11.mem_rowBR_reindex B e i' (s + 1) x
        rw [show toReal ((setupGame (d j).A g).submatrix e.symm e.symm) =
          B.submatrix e.symm e.symm from rfl, this, (hh s).2.2.1, Set.mem_singleton_iff]
        rw [Equiv.symm_apply_eq]
      · ext x
        rw [Set.mem_singleton_iff]
        have := Dev.T11.mem_colBR_reindex B e i (s + 1) x
        rw [show toReal ((setupGame (d j).A g).submatrix e.symm e.symm) =
          B.submatrix e.symm e.symm from rfl, this, (hh s).2.2.2.1, Set.mem_singleton_iff]
        rw [Equiv.symm_apply_eq]
    · intro t; rw [hii]
    · intro t ht
      have hgap : gap (toReal ((setupGame (d j).A g).submatrix e.symm e.symm)) (empirical i t) (empirical i' t)
          = gap B (empirical qj t) (empirical qj t) := by
        rw [show toReal ((setupGame (d j).A g).submatrix e.symm e.symm) =
          B.submatrix e.symm e.symm from rfl, Dev.T11.gap_reindex]
        rw [hi, hi']
      rw [hgap]
      exact hb t ht

end ArbSlowFP
end

theorem solution : type_of% @ArbSlowFP.chk_theorem_1_1 := @ArbSlowFP.chk_theorem_1_1
