-- Prove2me | solution 1 for AffineStorage.Ruin.rho_zero_pos
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-12T17:25:38.950965+00:00
-- url     : https://prove2.me/submissions/d253c8b5-9da2-4df6-92db-08c6a10e2b13

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

/-! Self-contained R4 completion (AffineStorage, mission 28408b89 / WP-6).
Inlines, in dependency order and with all import lines removed:
  phi/Measurability.lean, phi/Eq2Path.lean, phi/PayOff.lean,
  lemma/r4/KillEvent.lean, lemma/r4/KillEventMeasure.lean,
  wp0_fresh/WP2_smoke.lean, WP1_joint.lean, WP3_tau.lean, WP5_meas.lean,
  wp0_fresh/wp6/R4_comparison.lean.
No phi/ or attempt_root_push imports; axiom-clean. -/


/- ===== inlined: Measurability.lean ===== -/


open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `sInf S` is the least element of `S`, when `S` has one. -/
lemma nat_sInf_eq_iff_mem (S : Set ℕ) {n : ℕ} (hn : n ∈ S) (h : ∀ m ∈ S, n ≤ m) :
    sInf S = n := by
  refine le_antisymm (Nat.sInf_le hn) ?_
  exact h _ (Nat.sInf_mem ⟨n, hn⟩)

/-- If `sInf S = n` and `S` is nonempty, then `n` is the least element of `S`. -/
lemma nat_mem_of_sInf_eq (S : Set ℕ) {n : ℕ} (hne : S.Nonempty) (h : sInf S = n) :
    n ∈ S ∧ ∀ m ∈ S, n ≤ m := by
  subst h
  exact ⟨Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩

/-! ### Measurability in `ω` of the jump counts and of the surplus process

The walk (`B.Tup`, `B.Tdown`) and the jump counts are measurable functions of `ω`; this is the
first prerequisite for any measurability statement about the ruin time `τ` and hence about `ϱ`. -/

/-- If `S ω = {m : ℕ | ω ∈ A m}` is a measurable family of subsets of `ℕ`, then `ω ↦ sInf (S ω)`
is measurable. -/
theorem measurable_sInf_set (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) :
    Measurable fun ω => sInf {m : ℕ | ω ∈ A m} := by
  have key : ∀ n, {ω | sInf {m : ℕ | ω ∈ A m} = n} =
      (A n ∩ ⋂ m ∈ Finset.range n, (A m)ᶜ) ∪ ({ω | ∀ m, ω ∉ A m} ∩ {ω | n = 0}) := by
    intro n
    ext ω
    simp only [mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff, mem_union,
      mem_ofPred_eq]
    set S : Set ℕ := {m | ω ∈ A m} with hSdef
    have hSmem : ∀ m, m ∈ S ↔ ω ∈ A m := fun m => Iff.rfl
    constructor
    · intro h
      by_cases hne : S.Nonempty
      · obtain ⟨hmem, hle⟩ := nat_mem_of_sInf_eq S hne h
        refine Or.inl ⟨hmem, fun m hm => ?_⟩
        by_contra hc
        have hmS : m ∈ S := hc
        exact absurd hm (not_lt.mpr (hle m hmS))
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine Or.inr ⟨fun m => ?_, ?_⟩
        · by_contra hc
          have hm : m ∈ S := hc
          rw [hne] at hm
          exact absurd hm (by simp)
        · rw [← h, Nat.sInf_eq_zero]
          exact Or.inr hne
    · rintro (⟨hmem, hle⟩ | ⟨hall, hn0⟩)
      · have hstep : ∀ m ∈ S, n ≤ m := by
          intro m hm
          by_contra hc
          exact absurd hm (hle m (not_le.mp hc))
        exact nat_sInf_eq_iff_mem S hmem hstep
      · have hSempty : S = ∅ := by
          ext m
          simp only [hSdef, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact hall m
        rw [hSempty, hn0, Nat.sInf_eq_zero]
        exact Or.inr rfl
  refine measurable_to_countable' (fun n => ?_)
  show MeasurableSet {ω | sInf {m : ℕ | ω ∈ A m} = n}
  rw [key n]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter (hA n) (Finset.measurableSet_biInter _ (fun m _ => ?_))
    exact (hA m).compl
  · refine MeasurableSet.inter ?_ ?_
    · have : {ω | ∀ m, ω ∉ A m} = ⋂ m : ℕ, (A m)ᶜ := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter (fun m => (hA m).compl)
    · by_cases hn : n = 0 <;> simp [hn]

/-- The epoch of the `n`-th upward jump is a measurable function of `ω`. -/
theorem measurable_Tup (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) (n : ℕ) :
    Measurable (B.Tup n) := by
  unfold Basis.Tup
  exact Finset.measurable_sum _ (fun k _ => hZ (0, k))

/-- The epoch of the `n`-th claim is a measurable function of `ω`. -/
theorem measurable_Tdown (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) (n : ℕ) :
    Measurable (B.Tdown n) := by
  unfold Basis.Tdown
  exact Finset.measurable_sum _ (fun k _ => hZ (1, k))

/-- The number of upward jumps in `[0,t]` is a measurable function of `ω`. -/
theorem measurable_Nup (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) (t : ℝ) :
    Measurable fun ω => B.Nup t ω :=
  measurable_sInf_set (Ω := Ω) (fun m => {ω | t < B.Tup m ω})
    (fun m => measurableSet_lt measurable_const (measurable_Tup B hZ m))

/-- The number of claims in `[0,t]` is a measurable function of `ω`. -/
theorem measurable_Ndown (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) (t : ℝ) :
    Measurable fun ω => B.Ndown t ω :=
  measurable_sInf_set (Ω := Ω) (fun m => {ω | t < B.Tdown m ω})
    (fun m => measurableSet_lt measurable_const (measurable_Tdown B hZ m))

/-- The number of upward jumps in `[0,t)` is a measurable function of `ω`. -/
theorem measurable_NupBefore (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) (t : ℝ) :
    Measurable fun ω => B.NupBefore t ω :=
  measurable_sInf_set (Ω := Ω) (fun m => {ω | t ≤ B.Tup m ω})
    (fun m => measurableSet_le measurable_const (measurable_Tup B hZ m))

/-- The number of claims in `[0,t)` is a measurable function of `ω`. -/
theorem measurable_NdownBefore (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) (t : ℝ) :
    Measurable fun ω => B.NdownBefore t ω :=
  measurable_sInf_set (Ω := Ω) (fun m => {ω | t ≤ B.Tdown m ω})
    (fun m => measurableSet_le measurable_const (measurable_Tdown B hZ m))

/-- A finite sum with `ω`-dependent upper limit, written as an infinite sum of truncated terms,
is measurable. -/
theorem measurable_sum_range_of_measurable (K : Ω → ℕ) (hK : Measurable K)
    (G : ℕ → Ω → ℝ) (hG : ∀ n, Measurable (G n)) :
    Measurable fun ω => ∑ n ∈ Finset.range (K ω), G n ω := by
  have heq : (fun ω => ∑ n ∈ Finset.range (K ω), G n ω)
      = fun ω => ∑' n : ℕ, if n < K ω then G n ω else 0 := by
    funext ω
    rw [tsum_eq_sum (s := Finset.range (K ω)) (f := fun n => if n < K ω then G n ω else 0) ?_]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      simp only [Finset.mem_range] at hn
      simp [hn]
    · intro b hb
      simp only [Finset.mem_range, not_lt] at hb
      simp [hb]
  rw [heq]
  refine Measurable.tsum (fun n => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const hK) (hG n) measurable_const

/-- The surplus process is a measurable function of `ω` for each fixed time `t`. -/
theorem measurable_X (B : Basis Ω) (P : Params) (hZ : ∀ k, Measurable (B.Z k)) (x t : ℝ) :
    Measurable fun ω => B.X P x t ω := by
  have hG2 : ∀ n, Measurable fun ω => Real.exp (P.r * (t - B.Tup n ω)) * B.Z (2, n) ω :=
    fun n => (Real.measurable_exp.comp ((measurable_const).mul
      (measurable_const.sub (measurable_Tup B hZ n)))).mul (hZ (2, n))
  have hG3 : ∀ n, Measurable fun ω => Real.exp (P.r * (t - B.Tdown n ω)) * B.Z (3, n) ω :=
    fun n => (Real.measurable_exp.comp ((measurable_const).mul
      (measurable_const.sub (measurable_Tdown B hZ n)))).mul (hZ (3, n))
  have h1 : Measurable fun ω => ∑ n ∈ Finset.range (B.Nup t ω),
      Real.exp (P.r * (t - B.Tup n ω)) * B.Z (2, n) ω :=
    measurable_sum_range_of_measurable (fun ω => B.Nup t ω) (measurable_Nup B hZ t) _ hG2
  have h2 : Measurable fun ω => ∑ n ∈ Finset.range (B.Ndown t ω),
      Real.exp (P.r * (t - B.Tdown n ω)) * B.Z (3, n) ω :=
    measurable_sum_range_of_measurable (fun ω => B.Ndown t ω) (measurable_Ndown B hZ t) _ hG3
  exact ((measurable_const.add measurable_const).add h1).sub h2

/-- The left limit `X_{t-}` of the surplus process is a measurable function of `ω`. -/
theorem measurable_Xminus (B : Basis Ω) (P : Params) (hZ : ∀ k, Measurable (B.Z k)) (x t : ℝ) :
    Measurable fun ω => B.Xminus P x t ω := by
  have hG2 : ∀ n, Measurable fun ω => Real.exp (P.r * (t - B.Tup n ω)) * B.Z (2, n) ω :=
    fun n => (Real.measurable_exp.comp ((measurable_const).mul
      (measurable_const.sub (measurable_Tup B hZ n)))).mul (hZ (2, n))
  have hG3 : ∀ n, Measurable fun ω => Real.exp (P.r * (t - B.Tdown n ω)) * B.Z (3, n) ω :=
    fun n => (Real.measurable_exp.comp ((measurable_const).mul
      (measurable_const.sub (measurable_Tdown B hZ n)))).mul (hZ (3, n))
  have h1 : Measurable fun ω => ∑ n ∈ Finset.range (B.NupBefore t ω),
      Real.exp (P.r * (t - B.Tup n ω)) * B.Z (2, n) ω :=
    measurable_sum_range_of_measurable (fun ω => B.NupBefore t ω) (measurable_NupBefore B hZ t) _ hG2
  have h2 : Measurable fun ω => ∑ n ∈ Finset.range (B.NdownBefore t ω),
      Real.exp (P.r * (t - B.Tdown n ω)) * B.Z (3, n) ω :=
    measurable_sum_range_of_measurable (fun ω => B.NdownBefore t ω) (measurable_NdownBefore B hZ t) _ hG3
  exact ((measurable_const.add measurable_const).add h1).sub h2


end AffineStorage.Ruin


/- ===== inlined: Eq2Path.lean ===== -/

open MeasureTheory ProbabilityTheory Filter Topology
open AffineStorage.Ruin

/-! ### Counting functions of an increasing sequence of epochs -/

lemma affRuin2_cnt_mem {S : ℕ → ℝ} (hex : ∀ b, ∃ n, b < S n) (t : ℝ) :
    t < S (sInf {n | t < S n}) := Nat.sInf_mem (hex t)

lemma affRuin2_cnt_lt {S : ℕ → ℝ} (t : ℝ) {n : ℕ} (hn : n < sInf {n | t < S n}) : S n ≤ t :=
  not_lt.mp (Nat.notMem_of_lt_sInf hn)

/-- The counting function is constant on `[t, S (N t))`. -/
lemma affRuin2_cnt_right {S : ℕ → ℝ} (hex : ∀ b, ∃ n, b < S n) (t s : ℝ) (hts : t ≤ s)
    (hs : s < S (sInf {n | t < S n})) : sInf {n | s < S n} = sInf {n | t < S n} := by
  refine le_antisymm (Nat.sInf_le hs) ?_
  by_contra h
  push Not at h
  have h1 := affRuin2_cnt_lt (S := S) t h
  have h2 := affRuin2_cnt_mem hex s
  linarith

/-- Just left of `t`, the counting function equals the "strictly before" count. -/
lemma affRuin2_cnt_left {S : ℕ → ℝ} (hmono : StrictMono S) (hex : ∀ b, ∃ n, b < S n) (t : ℝ) :
    ∃ lb < t, ∀ s ∈ Set.Ioo lb t, sInf {n | s < S n} = sInf {n | t ≤ S n} := by
  have hexb : ({n | t ≤ S n} : Set ℕ).Nonempty := by
    obtain ⟨n, hn⟩ := hex t; exact ⟨n, hn.le⟩
  have hK : t ≤ S (sInf {n | t ≤ S n}) := Nat.sInf_mem hexb
  have hbelow : ∀ n, n < sInf {n | t ≤ S n} → S n < t :=
    fun n hn => not_le.mp (Nat.notMem_of_lt_sInf hn)
  rcases Nat.eq_zero_or_pos (sInf {n | t ≤ S n}) with h0 | hpos
  · refine ⟨t - 1, by linarith, fun s hs => ?_⟩
    rw [h0] at hK ⊢
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show s < S 0 by linarith [hs.2]))
  · set K := sInf {n | t ≤ S n} with hK_def
    refine ⟨S (K - 1), hbelow _ (by omega), fun s hs => ?_⟩
    refine le_antisymm (Nat.sInf_le (show s < S K by linarith [hs.2])) ?_
    by_contra h
    push Not at h
    have hmem := Nat.sInf_mem (show ({n | s < S n} : Set ℕ).Nonempty from hex s)
    have : S (sInf {n | s < S n}) ≤ S (K - 1) := hmono.monotone (by omega)
    simp only [Set.mem_setOf_eq] at hmem
    linarith [hs.1]

lemma affRuin2_cnt_at {S : ℕ → ℝ} (hmono : StrictMono S) (n : ℕ) :
    sInf {m | S n < S m} = n + 1 := by
  refine le_antisymm (Nat.sInf_le (show S n < S (n + 1) from hmono (Nat.lt_succ_self n))) ?_
  by_contra h
  push Not at h
  have hmem := Nat.sInf_mem (show ({m | S n < S m} : Set ℕ).Nonempty from ⟨n + 1, hmono (Nat.lt_succ_self n)⟩)
  simp only [Set.mem_setOf_eq] at hmem
  have : S (sInf {m | S n < S m}) ≤ S n := hmono.monotone (by omega)
  linarith

lemma affRuin2_cntb_at {S : ℕ → ℝ} (hmono : StrictMono S) (n : ℕ) :
    sInf {m | S n ≤ S m} = n := by
  refine le_antisymm (Nat.sInf_le (show S n ≤ S n from le_rfl)) ?_
  by_contra h
  push Not at h
  have hmem := Nat.sInf_mem (show ({m | S n ≤ S m} : Set ℕ).Nonempty from ⟨n, show S n ≤ S n from le_rfl⟩)
  simp only [Set.mem_setOf_eq] at hmem
  have : S (sInf {m | S n ≤ S m}) < S n := hmono h
  linarith

lemma affRuin2_cnt_eq_cntb {S : ℕ → ℝ} (t : ℝ) (hne : ∀ m, S m ≠ t) :
    sInf {m | t < S m} = sInf {m | t ≤ S m} := by
  congr 1
  ext m
  simp only [Set.mem_setOf_eq]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm (hne m))⟩

/-! ### Pathwise analysis of the closed form -/

section Path
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The closed form with frozen jump counts `N`, `M`. -/
noncomputable def affRuin2_g (B : Basis Ω) (P : Params) (x : ℝ) (ω : Ω) (N M : ℕ) (s : ℝ) : ℝ :=
  x * Real.exp (P.r * s) + P.p / P.r * (Real.exp (P.r * s) - 1)
    + ∑ n ∈ Finset.range N, Real.exp (P.r * (s - B.Tup n ω)) * B.Z (2, n) ω
    - ∑ n ∈ Finset.range M, Real.exp (P.r * (s - B.Tdown n ω)) * B.Z (3, n) ω

lemma affRuin2_g_cont (B : Basis Ω) (P : Params) (x : ℝ) (ω : Ω) (N M : ℕ) :
    Continuous (affRuin2_g B P x ω N M) := by
  unfold affRuin2_g
  fun_prop

lemma affRuin2_X_eq (B : Basis Ω) (P : Params) (x s : ℝ) (ω : Ω) :
    B.X P x s ω = affRuin2_g B P x ω (B.Nup s ω) (B.Ndown s ω) s := rfl

lemma affRuin2_Xminus_eq (B : Basis Ω) (P : Params) (x s : ℝ) (ω : Ω) :
    B.Xminus P x s ω = affRuin2_g B P x ω (B.NupBefore s ω) (B.NdownBefore s ω) s := rfl

lemma affRuin2_strictMono (B : Basis Ω) (i : Fin 4) (ω : Ω) (hz : ∀ k, 0 < B.Z (i, k) ω) :
    StrictMono (fun n => ∑ k ∈ Finset.range (n + 1), B.Z (i, k) ω) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  show ∑ k ∈ Finset.range (n + 1), B.Z (i, k) ω < ∑ k ∈ Finset.range (n + 1 + 1), B.Z (i, k) ω
  rw [Finset.sum_range_succ _ (n + 1)]
  linarith [hz (n + 1)]

lemma affRuin2_path (P : Params) (B : Basis Ω) (x : ℝ) (ω : Ω)
    (hz0 : ∀ k, 0 < B.Z (0, k) ω) (hz1 : ∀ k, 0 < B.Z (1, k) ω)
    (hu : ∀ b, ∃ n, b < B.Tup n ω) (hd : ∀ b, ∃ n, b < B.Tdown n ω)
    (hne : ∀ n m, B.Tup n ω ≠ B.Tdown m ω) :
    B.X P x 0 ω = x ∧
    (∀ t, ContinuousWithinAt (fun s => B.X P x s ω) (Set.Ici t) t) ∧
    (∀ t, Tendsto (fun s => B.X P x s ω) (𝓝[<] t) (𝓝 (B.Xminus P x t ω))) ∧
    (∀ n, B.X P x (B.Tup n ω) ω - B.Xminus P x (B.Tup n ω) ω = B.Z (2, n) ω) ∧
    (∀ n, B.X P x (B.Tdown n ω) ω - B.Xminus P x (B.Tdown n ω) ω = -B.Z (3, n) ω) := by
  have hmu : StrictMono (fun n => B.Tup n ω) := affRuin2_strictMono B 0 ω hz0
  have hmd : StrictMono (fun n => B.Tdown n ω) := affRuin2_strictMono B 1 ω hz1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `X_0 = x`
    have h0u : B.Nup 0 ω = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      show (0:ℝ) < B.Tup 0 ω
      simp only [Basis.Tup, zero_add, Finset.sum_range_one]; exact hz0 0
    have h0d : B.Ndown 0 ω = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      show (0:ℝ) < B.Tdown 0 ω
      simp only [Basis.Tdown, zero_add, Finset.sum_range_one]; exact hz1 0
    rw [affRuin2_X_eq, h0u, h0d]
    simp [affRuin2_g]
  · -- right-continuity
    intro t
    set N0 := B.Nup t ω
    set M0 := B.Ndown t ω
    have hN : t < B.Tup N0 ω := affRuin2_cnt_mem (S := fun n => B.Tup n ω) hu t
    have hM : t < B.Tdown M0 ω := affRuin2_cnt_mem (S := fun n => B.Tdown n ω) hd t
    have hev : (fun s => B.X P x s ω) =ᶠ[𝓝[≥] t] affRuin2_g B P x ω N0 M0 := by
      filter_upwards [Ico_mem_nhdsGE (lt_min hN hM)] with s hs
      have e1 : B.Nup s ω = N0 := affRuin2_cnt_right (S := fun n => B.Tup n ω) hu t s hs.1
        (lt_of_lt_of_le hs.2 (min_le_left _ _))
      have e2 : B.Ndown s ω = M0 := affRuin2_cnt_right (S := fun n => B.Tdown n ω) hd t s hs.1
        (lt_of_lt_of_le hs.2 (min_le_right _ _))
      rw [affRuin2_X_eq, e1, e2]
    exact ((affRuin2_g_cont B P x ω N0 M0).continuousWithinAt).congr_of_eventuallyEq hev rfl
  · -- left limits
    intro t
    obtain ⟨l1, hl1, h1⟩ := affRuin2_cnt_left (S := fun n => B.Tup n ω) hmu hu t
    obtain ⟨l2, hl2, h2⟩ := affRuin2_cnt_left (S := fun n => B.Tdown n ω) hmd hd t
    have hev : affRuin2_g B P x ω (B.NupBefore t ω) (B.NdownBefore t ω) =ᶠ[𝓝[<] t]
        (fun s => B.X P x s ω) := by
      filter_upwards [Ioo_mem_nhdsLT (max_lt hl1 hl2)] with s hs
      have e1 : B.Nup s ω = B.NupBefore t ω :=
        h1 s ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2⟩
      have e2 : B.Ndown s ω = B.NdownBefore t ω :=
        h2 s ⟨lt_of_le_of_lt (le_max_right _ _) hs.1, hs.2⟩
      rw [affRuin2_X_eq, e1, e2]
    rw [affRuin2_Xminus_eq]
    exact (((affRuin2_g_cont B P x ω _ _).tendsto t).mono_left nhdsWithin_le_nhds).congr' hev
  · -- jumps up
    intro n
    have e1 : B.Nup (B.Tup n ω) ω = n + 1 := affRuin2_cnt_at (S := fun n => B.Tup n ω) hmu n
    have e2 : B.NupBefore (B.Tup n ω) ω = n := affRuin2_cntb_at (S := fun n => B.Tup n ω) hmu n
    have e3 : B.Ndown (B.Tup n ω) ω = B.NdownBefore (B.Tup n ω) ω :=
      affRuin2_cnt_eq_cntb (S := fun n => B.Tdown n ω) _ fun m => (hne n m).symm
    rw [affRuin2_X_eq, affRuin2_Xminus_eq, e1, e2, e3]
    simp only [affRuin2_g, Finset.sum_range_succ, sub_self, mul_zero, Real.exp_zero, one_mul]
    ring
  · -- jumps down
    intro n
    have e1 : B.Ndown (B.Tdown n ω) ω = n + 1 := affRuin2_cnt_at (S := fun n => B.Tdown n ω) hmd n
    have e2 : B.NdownBefore (B.Tdown n ω) ω = n :=
      affRuin2_cntb_at (S := fun n => B.Tdown n ω) hmd n
    have e3 : B.Nup (B.Tdown n ω) ω = B.NupBefore (B.Tdown n ω) ω :=
      affRuin2_cnt_eq_cntb (S := fun n => B.Tup n ω) _ fun m => hne m n
    rw [affRuin2_X_eq, affRuin2_Xminus_eq, e1, e2, e3]
    simp only [affRuin2_g, Finset.sum_range_succ, sub_self, mul_zero, Real.exp_zero, one_mul]
    ring

end Path

/-! ### Facts about the exponential law -/

lemma affRuin2_exp_apply (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    expMeasure c s = ∫⁻ y in s, exponentialPDF c y := by
  show (volume.withDensity (gammaPDF 1 c)) s = _
  rw [withDensity_apply _ hs]
  rfl

lemma affRuin2_exp_Iic_zero (c : ℝ) (hc : 0 < c) : expMeasure c (Set.Iic 0) = 0 := by
  rw [affRuin2_exp_apply c measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hc]
  simp

lemma affRuin2_exp_Ioi_one_pos (c : ℝ) (hc : 0 < c) : expMeasure c (Set.Ioi 1) ≠ 0 := by
  have := isProbabilityMeasure_expMeasure hc
  have h1 : expMeasure c (Set.Iic 1) = ENNReal.ofReal (1 - Real.exp (-c)) := by
    rw [affRuin2_exp_apply c measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hc]
    simp
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h1]
  refine (tsub_pos_iff_lt.mpr ?_).ne'
  exact ENNReal.ofReal_lt_one.mpr (by linarith [Real.exp_pos (-c)])

lemma affRuin2_exp_singleton (c a : ℝ) : expMeasure c {a} = 0 := by
  rw [affRuin2_exp_apply c (measurableSet_singleton a)]
  exact setLIntegral_measure_zero _ _ (Real.volume_singleton)

/-! ### Almost-sure properties of the primitives -/

section AS
variable {Ω : Type*} [MeasurableSpace Ω]

lemma affRuin2_pos (B : Basis Ω) (hm : ∀ k, Measurable (B.Z k)) (c : ℝ) (hc : 0 < c)
    (i : Fin 4) (hlaw : ∀ n, B.P.map (B.Z (i, n)) = expMeasure c) :
    ∀ᵐ ω ∂B.P, ∀ k, 0 < B.Z (i, k) ω := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have : {ω | ¬ 0 < B.Z (i, k) ω} = B.Z (i, k) ⁻¹' Set.Iic 0 := by
    ext ω; simp
  rw [this, ← Measure.map_apply (hm _) measurableSet_Iic, hlaw k, affRuin2_exp_Iic_zero c hc]

lemma affRuin2_tendsto (B : Basis Ω) (hprob : IsProbabilityMeasure B.P)
    (hm : ∀ k, Measurable (B.Z k)) (hind : iIndepFun B.Z B.P) (c : ℝ) (hc : 0 < c)
    (i : Fin 4) (hlaw : ∀ n, B.P.map (B.Z (i, n)) = expMeasure c) :
    ∀ᵐ ω ∂B.P, ∀ b : ℝ, ∃ n, b < ∑ k ∈ Finset.range (n + 1), B.Z (i, k) ω := by
  set E : ℕ → Set Ω := fun k => B.Z (i, k) ⁻¹' Set.Ioi 1 with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k => hm _ measurableSet_Ioi
  have hEind : iIndepSet E B.P := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro s
    have hi := (hind.precomp (g := fun k : ℕ => (i, k))
      (fun a b h => by simpa using h)).measure_inter_preimage_eq_mul s
      (sets := fun _ => Set.Ioi (1:ℝ)) (fun _ _ => measurableSet_Ioi)
    simpa [hE] using hi
  have hEμ : ∀ k, B.P (E k) = expMeasure c (Set.Ioi 1) := by
    intro k
    rw [hE, ← Measure.map_apply (hm _) measurableSet_Ioi, hlaw k]
  have hsum : (∑' k, B.P (E k)) = ⊤ := by
    simp only [hEμ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (affRuin2_exp_Ioi_one_pos c hc)
  have hlim := measure_limsup_eq_one hEm hEind hsum
  have hae : ∀ᵐ ω ∂B.P, ω ∈ limsup E atTop := by
    rw [ae_iff]
    have hL : MeasurableSet (limsup E atTop) := MeasurableSet.measurableSet_limsup hEm
    have : {ω | ¬ ω ∈ limsup E atTop} = (limsup E atTop)ᶜ := rfl
    rw [this, measure_compl hL (measure_ne_top _ _), hlim, measure_univ, tsub_self]
  filter_upwards [hae, affRuin2_pos B hm c hc i hlaw] with ω hω hpos
  rw [mem_limsup_iff_frequently_mem] at hω
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1), B.Z (i, k) ω
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun k _ => (hpos k).le
  have key : ∀ m : ℕ, ∃ n, (m : ℝ) ≤ S n := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa using hS0 0⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn'1, hn'2⟩ := (Filter.frequently_atTop.mp hω) (n + 1)
      refine ⟨n', ?_⟩
      have hnot : n' ∉ Finset.range (n + 1) := by simp; omega
      have hsub : insert n' (Finset.range (n + 1)) ⊆ Finset.range (n' + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_range] at hk ⊢
        omega
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k => B.Z (i, k) ω) (fun k _ _ => (hpos k).le)
      rw [Finset.sum_insert hnot] at h1
      have h2 : (1:ℝ) < B.Z (i, n') ω := hn'2
      push_cast
      simp only [S] at hn ⊢
      linarith
  intro b
  obtain ⟨n, hn⟩ := key (⌈b⌉₊ + 1)
  refine ⟨n, ?_⟩
  have := Nat.le_ceil b
  push_cast at hn
  simp only [S] at hn
  linarith

/-- If `X` is independent of `W` and the law of `X` has no atoms, then `X ≠ W` a.s. -/
lemma affRuin2_ne {X W : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Measurable X) (hW : Measurable W) (hind : IndepFun X W μ)
    (hatom : ∀ a, μ.map X {a} = 0) : μ {ω | X ω = W ω} = 0 := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have : {ω | X ω = W ω} = (fun ω => (X ω, W ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [this, ← Measure.map_apply (hX.prodMk hW) hD,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).mp hind]
  have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsProbabilityMeasure (μ.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  rw [Measure.prod_apply_symm hD]
  have : ∀ y : ℝ, (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by
    intro y; ext x; simp
  simp only [this, hatom, lintegral_zero]

end AS

section Final
variable {Ω : Type*} [MeasurableSpace Ω]

lemma affRuin2_neq (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) (n m : ℕ) :
    B.P {ω | B.Tup n ω = B.Tdown m ω} = 0 := by
  obtain ⟨hprob, hm, hind, h0, -, -, -⟩ := hB
  have hlp : 0 < P.lamPlus := hS.2.2.1
  set S : Finset (Fin 4 × ℕ) := {((0 : Fin 4), 0)} with hSdef
  set T : Finset (Fin 4 × ℕ) := (Finset.range n).image (fun k => ((0 : Fin 4), k + 1)) ∪
    (Finset.range (m + 1)).image (fun k => ((1 : Fin 4), k)) with hTdef
  have hST : Disjoint S T := by
    rw [hSdef, Finset.disjoint_singleton_left, hTdef]
    simp
  have hI := hind.indepFun_finset S T hST hm
  set φ : (S → ℝ) → ℝ := fun v => v ⟨((0 : Fin 4), 0), Finset.mem_singleton_self _⟩
  set ψ : (T → ℝ) → ℝ := fun v =>
    (∑ k ∈ Finset.range (m + 1),
      (if h : ((1 : Fin 4), k) ∈ T then v ⟨((1 : Fin 4), k), h⟩ else 0))
    - ∑ k ∈ Finset.range n,
      (if h : ((0 : Fin 4), k + 1) ∈ T then v ⟨((0 : Fin 4), k + 1), h⟩ else 0) with hψdef
  have hφm : Measurable φ := measurable_pi_apply _
  have hψm : Measurable ψ := by
    refine (Finset.measurable_sum _ fun k _ => ?_).sub (Finset.measurable_sum _ fun k _ => ?_)
    · by_cases h : ((1 : Fin 4), k) ∈ T
      · simp only [dif_pos h]; exact measurable_pi_apply _
      · simp only [dif_neg h]; exact measurable_const
    · by_cases h : ((0 : Fin 4), k + 1) ∈ T
      · simp only [dif_pos h]; exact measurable_pi_apply _
      · simp only [dif_neg h]; exact measurable_const
  have hI2 := hI.comp hφm hψm
  have hX : (φ ∘ fun a (i : S) => B.Z (↑i) a) = fun ω => B.Z ((0 : Fin 4), 0) ω := rfl
  have hW : (ψ ∘ fun a (i : T) => B.Z (↑i) a) =
      fun ω => B.Tdown m ω - (B.Tup n ω - B.Z ((0 : Fin 4), 0) ω) := by
    funext ω
    have m1 : ∀ k ∈ Finset.range (m + 1), ((1 : Fin 4), k) ∈ T := by
      intro k hk
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
    have m0 : ∀ k ∈ Finset.range n, ((0 : Fin 4), k + 1) ∈ T := by
      intro k hk
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem (fun k => ((0 : Fin 4), k + 1)) hk)
    simp only [Function.comp, hψdef]
    rw [Finset.sum_congr rfl (fun k hk => dif_pos (m1 k hk)),
      Finset.sum_congr rfl (fun k hk => dif_pos (m0 k hk))]
    simp only [Basis.Tup, Basis.Tdown, Finset.sum_range_succ' _ n]
    ring
  rw [hX, hW] at hI2
  have hset : {ω | B.Tup n ω = B.Tdown m ω} =
      {ω | B.Z ((0 : Fin 4), 0) ω = B.Tdown m ω - (B.Tup n ω - B.Z ((0 : Fin 4), 0) ω)} := by
    ext ω; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  have hWm : Measurable fun ω => B.Tdown m ω - (B.Tup n ω - B.Z ((0 : Fin 4), 0) ω) := by
    refine (Finset.measurable_sum _ fun k _ => hm _).sub
      ((Finset.measurable_sum _ fun k _ => hm _).sub (hm _))
  exact affRuin2_ne (hm _) hWm hI2 (fun a => by rw [h0 0]; exact affRuin2_exp_singleton _ a)

/-- `eq_2` (accepted on the platform, `eq2_solution.lean`), renamed: the path regularity of
the surplus process. -/
theorem affRuin2_ae_path (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) (x : ℝ) :
    (∀ (ω : Ω) (tm tp : ℝ), tm < tp →
        (∀ n, B.Tup n ω ∉ Set.Ioo tm tp ∧ B.Tdown n ω ∉ Set.Ioo tm tp) →
        ∀ t ∈ Set.Ioo tm tp, B.X P x t ω =
          B.X P x tm ω * Real.exp (P.r * (t - tm))
            + P.p / P.r * (Real.exp (P.r * (t - tm)) - 1)) ∧
    (∀ᵐ ω ∂B.P,
      B.X P x 0 ω = x ∧
      (∀ t, ContinuousWithinAt (fun s => B.X P x s ω) (Set.Ici t) t) ∧
      (∀ t, Tendsto (fun s => B.X P x s ω) (𝓝[<] t) (𝓝 (B.Xminus P x t ω))) ∧
      (∀ n, B.X P x (B.Tup n ω) ω - B.Xminus P x (B.Tup n ω) ω = B.Z (2, n) ω) ∧
      (∀ n, B.X P x (B.Tdown n ω) ω - B.Xminus P x (B.Tdown n ω) ω = -B.Z (3, n) ω)) := by
  constructor
  · intro ω tm tp _ hno t ht
    have hsets : ∀ T : ℕ → ℝ, (∀ n, T n ∉ Set.Ioo tm tp) →
        sInf {n | t < T n} = sInf {n | tm < T n} := by
      intro T hT
      congr 1
      ext n
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h; linarith [ht.1]
      · intro h
        by_contra hc
        push Not at hc
        exact hT n ⟨h, lt_of_le_of_lt hc ht.2⟩
    have e1 : B.Nup t ω = B.Nup tm ω := hsets (fun n => B.Tup n ω) fun n => (hno n).1
    have e2 : B.Ndown t ω = B.Ndown tm ω := hsets (fun n => B.Tdown n ω) fun n => (hno n).2
    rw [affRuin2_X_eq, affRuin2_X_eq, e1, e2]
    simp only [affRuin2_g]
    have hexp : ∀ a : ℝ, Real.exp (P.r * (t - a)) = Real.exp (P.r * (tm - a)) *
        Real.exp (P.r * (t - tm)) := by
      intro a; rw [← Real.exp_add]; ring_nf
    have hexp0 : Real.exp (P.r * t) = Real.exp (P.r * tm) * Real.exp (P.r * (t - tm)) := by
      rw [← Real.exp_add]; ring_nf
    have hs1 : ∑ i ∈ Finset.range (B.Nup tm ω), Real.exp (P.r * (t - B.Tup i ω)) * B.Z (2, i) ω
        = (∑ i ∈ Finset.range (B.Nup tm ω), Real.exp (P.r * (tm - B.Tup i ω)) * B.Z (2, i) ω)
          * Real.exp (P.r * (t - tm)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hexp]; ring
    have hs2 : ∑ i ∈ Finset.range (B.Ndown tm ω), Real.exp (P.r * (t - B.Tdown i ω)) * B.Z (3, i) ω
        = (∑ i ∈ Finset.range (B.Ndown tm ω), Real.exp (P.r * (tm - B.Tdown i ω)) * B.Z (3, i) ω)
          * Real.exp (P.r * (t - tm)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hexp]; ring
    rw [hs1, hs2, hexp0]
    ring
  · obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
    have hlp : 0 < P.lamPlus := hS.2.2.1
    have hlm : 0 < P.lamMinus := hS.2.2.2.1
    have hneq : ∀ᵐ ω ∂B.P, ∀ n m, B.Tup n ω ≠ B.Tdown m ω := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro m
      rw [ae_iff]
      simpa using affRuin2_neq P hS B ⟨hprob, hm, hind, h0, h1, h2, h3⟩ n m
    filter_upwards [affRuin2_pos B hm _ hlp 0 h0, affRuin2_pos B hm _ hlm 1 h1,
      affRuin2_tendsto B hprob hm hind _ hlp 0 h0, affRuin2_tendsto B hprob hm hind _ hlm 1 h1,
      hneq] with ω hz0 hz1 hu hd hne
    exact affRuin2_path P B x ω hz0 hz1 hu hd hne

end Final


/- ===== inlined: PayOff.lean ===== -/


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### R2 — the ruin penalty is bounded by `1` on the ruin event

At ruin (`τ_x < ∞`) one has `X_τ ≤ 0 ≤ X_{τ-}`: the first by right-continuity of the surplus
path at the infimum-defining time `τ`, the second because `X_s > 0` for every `s ∈ (0, τ)`
(minimality of the infimum) and `X_{τ-}` is the left limit. With `α, β, γ ≥ 0` the exponent
`-α τ + β X_τ - γ X_{τ-}` is therefore `≤ 0`, so the penalty `e^{-ατ + βX_τ - γX_{τ-}} ≤ 1`.
On `{τ = ∞}` the indicator `1{τ < s}` vanishes, which is why the bound is stated only on
`{τ < ∞}` (for `x > 0` the unconditional a.e. bound `payoff ≤ 1` is false: on `{τ = ∞}` the
penalty reads `e^{(β-γ)x}`). -/

/-- For `s ∈ (0, τ_x)` the surplus is strictly positive: otherwise `s` would belong to the
infimum set defining `τ_x` and force `τ_x ≤ ofReal s < τ_x`. -/
lemma X_pos_of_lt_tau (P : Params) (B : Basis Ω) (x : ℝ) (ω : Ω)
    (hτ : B.tau P x ω < ⊤) {s : ℝ} (hs0 : 0 < s) (hst : s < (B.tau P x ω).toReal) :
    0 < B.X P x s ω := by
  by_contra h
  push Not at h -- h : B.X P x s ω ≤ 0
  have hmem : B.tau P x ω ≤ ENNReal.ofReal s := by
    have e : B.tau P x ω = ⨅ (s' : ℝ) (_ : 0 < s' ∧ B.X P x s' ω ≤ 0), ENNReal.ofReal s' := rfl
    rw [e]
    exact le_trans (iInf_le _ s) (iInf_le _ ⟨hs0, h⟩)
  have ht : B.tau P x ω = ENNReal.ofReal (B.tau P x ω).toReal :=
    (ENNReal.ofReal_toReal (ne_of_lt hτ)).symm
  rw [ht] at hmem
  have := (ENNReal.ofReal_le_ofReal_iff hs0.le).mp hmem
  linarith

/-- **R2 ingredient 1**: at a finite ruin time `τ`, the surplus satisfies `X_τ ≤ 0`.
Uses right-continuity of the path at every time (the a.s. fact supplied by `eq_2`): if `X_t > 0`
at `t = τ.toReal`, then `X > 0` on `[t, t+ε)` for some `ε > 0`, so the infimum set of `τ` avoids
`[t, t+ε)` entirely and `τ ≥ ofReal (t+ε) > ofReal t = τ`, a contradiction. -/
theorem X_tau_le_zero (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) (x : ℝ) :
    ∀ᵐ ω ∂B.P, B.tau P x ω < ⊤ → B.X P x (B.tau P x ω).toReal ω ≤ 0 := by
  have hpath := (affRuin2_ae_path P hS B hB x).2
  filter_upwards [hpath] with ω hω
  intro hτ
  set t := (B.tau P x ω).toReal with ht_def
  have hτ' : B.tau P x ω = ENNReal.ofReal t := by
    rw [ht_def]; exact (ENNReal.ofReal_toReal (ne_of_lt hτ)).symm
  by_contra hneg
  push Not at hneg -- 0 < X_t
  -- right-continuity at t keeps X positive on a right-neighbourhood of t
  have hcont : ContinuousWithinAt (fun s => B.X P x s ω) (Set.Ici t) t := hω.2.1 t
  have hev : ∀ᶠ s in 𝓝[Set.Ici t] t, 0 < B.X P x s ω :=
    Filter.Tendsto.eventually hcont (isOpen_Ioi.mem_nhds hneg)
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_inf_iff.mp hev
  have hW' : Set.Ici t ⊆ W := by simpa using hW
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hV'⟩
  have hpos_on : ∀ s ∈ Set.Ico t (t + ε), 0 < B.X P x s ω := by
    intro s hs
    have hb : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hgoal : s ∈ {u | 0 < B.X P x u ω} := by
      rw [hVW]
      exact ⟨hV' hb, hW' hs.1⟩
    exact hgoal
  -- the infimum set of τ avoids [t, t+ε), hence τ ≥ ofReal (t+ε)
  have hlow : ENNReal.ofReal (t + ε) ≤ B.tau P x ω := by
    show ENNReal.ofReal (t + ε) ≤ ⨅ (s' : ℝ) (_ : 0 < s' ∧ B.X P x s' ω ≤ 0), ENNReal.ofReal s'
    refine le_iInf fun s' => le_iInf fun hs' => ?_
    have : t + ε ≤ s' := by
      by_contra hc
      push Not at hc -- s' < t + ε
      by_cases hst : s' < t
      · have := X_pos_of_lt_tau P B x ω hτ hs'.1 hst
        linarith [hs'.2]
      · exact absurd (hpos_on s' ⟨not_lt.mp hst, hc⟩) (not_lt.mpr hs'.2)
    exact ENNReal.ofReal_le_ofReal this
  rw [hτ'] at hlow
  have ht0 : 0 ≤ t := by rw [ht_def]; exact ENNReal.toReal_nonneg
  have hlt : ENNReal.ofReal t < ENNReal.ofReal (t + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact absurd hlow (not_le.mpr hlt)

/-- **R2 ingredient 2**: at a finite ruin time `τ`, the left limit satisfies `0 ≤ X_{τ-}`
(for `x ≥ 0`). For `τ > 0` this is the left limit of a function that is positive on `(0, τ)`;
for `τ = 0`, `X_{0-}` degenerates to `X_0 = x ≥ 0`. -/
theorem Xminus_tau_ge_zero (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    (x : ℝ) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂B.P, B.tau P x ω < ⊤ → 0 ≤ B.Xminus P x (B.tau P x ω).toReal ω := by
  have hpath := (affRuin2_ae_path P hS B hB x).2
  have hz0 := affRuin2_pos B hB.2.1 P.lamPlus hS.2.2.1 0 hB.2.2.2.1
  have hz1 := affRuin2_pos B hB.2.1 P.lamMinus hS.2.2.2.1 1 hB.2.2.2.2.1
  filter_upwards [hpath, hz0, hz1] with ω hω hz0ω hz1ω
  intro hτ
  set t := (B.tau P x ω).toReal with ht_def
  by_cases ht0 : t = 0
  · -- t = 0: no jump strictly before 0, so X_{0-} = X_0 = x ≥ 0
    have hTup0 : (0 : ℝ) ≤ B.Tup 0 ω := by
      simp only [Basis.Tup]
      exact Finset.sum_nonneg fun k _ => le_of_lt (hz0ω k)
    have hNup : B.NupBefore 0 ω = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      simpa using hTup0
    have hTdown0 : (0 : ℝ) ≤ B.Tdown 0 ω := by
      simp only [Basis.Tdown]
      exact Finset.sum_nonneg fun k _ => le_of_lt (hz1ω k)
    have hNd : B.NdownBefore 0 ω = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
      simpa using hTdown0
    have hXm0 : B.Xminus P x 0 ω = x := by
      simp only [hNup, hNd, Basis.Xminus, Finset.sum_range_zero]
      rw [show Real.exp (P.r * 0) = 1 by rw [mul_zero, Real.exp_zero]]
      ring
    rw [ht0, hXm0]
    exact hx
  · -- t > 0: X_s > 0 on (0, t), and X_{t-} is the left limit there
    have htpos : 0 < t := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ht0)
    have hlim := hω.2.2.1 t
    have hev : ∀ᶠ s in 𝓝[<] t, 0 ≤ B.X P x s ω := by
      filter_upwards [Ioo_mem_nhdsLT (show t / 2 < t by linarith)] with s hs
      exact (X_pos_of_lt_tau P B x ω hτ (by linarith [htpos, hs.1])
        (by linarith [hs.2, ht_def])).le
    exact ge_of_tendsto_of_frequently hlim hev.frequently

/-- **R2, main statement**: on `{τ_x < ∞}` (and `x ≥ 0`) the penalty is at most `1`. -/
theorem ae_payoff_le_one (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂B.P, B.tau P x ω < ⊤ → B.payoff P x ω ≤ 1 := by
  filter_upwards [X_tau_le_zero P hS B hB x, Xminus_tau_ge_zero P hS B hB x hx]
    with ω h1 h2
  intro hτ
  have hX := h1 hτ
  have hXm := h2 hτ
  have ht0 : 0 ≤ (B.tau P x ω).toReal := ENNReal.toReal_nonneg
  have hα : 0 ≤ P.α := hS.2.2.2.2.2.2.1
  have hβ : 0 ≤ P.β := hS.2.2.2.2.2.2.2.1
  have hγ : 0 ≤ P.γ := hS.2.2.2.2.2.2.2.2.1
  have e1 : -(P.α * (B.tau P x ω).toReal) ≤ 0 := neg_nonpos.mpr (mul_nonneg hα ht0)
  have e2 : P.β * B.X P x (B.tau P x ω).toReal ω ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ hX
  have e3 : -(P.γ * B.Xminus P x (B.tau P x ω).toReal ω) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hγ hXm)
  show Real.exp (-(P.α * (B.tau P x ω).toReal) + P.β * B.X P x (B.tau P x ω).toReal ω
      - P.γ * B.Xminus P x (B.tau P x ω).toReal ω) ≤ 1
  refine (Real.exp_le_exp.mpr ?_).trans_eq Real.exp_zero
  linarith

/-- The ruin-horizon indicator of the penalty is a.e. at most `1` for every horizon `s`:
outside `{τ < s}` the indicator vanishes, inside it the penalty is `≤ 1` by `ae_payoff_le_one`. -/
theorem indicator_payoff_le_one (P : Params) (hS : P.Standing) (B : Basis Ω)
    (hB : B.IsValid P) {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    ∀ᵐ ω ∂B.P, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ≤ 1 := by
  filter_upwards [ae_payoff_le_one P hS B hB hx] with ω hω
  rw [Set.indicator_apply]
  split_ifs with h
  · have h' : B.tau P x ω < ENNReal.ofReal s := h
    exact hω (lt_trans h' ENNReal.ofReal_lt_top)
  · exact zero_le_one

/-- `ϱ(x) ≤ 1` as soon as the *ruin indicator* `1{τ_x < T}·payoff` is a.e. at most `1` for
every horizon `T`. (Copy-forward of the asset proved in `attempt_eq5/rho_bound.lean`; the
statement is the form the model delivers.) -/
theorem rho_le_one_of_indicator_le_one (P : Params) (B : Basis Ω) (hν : 0 < P.ν)
    [IsProbabilityMeasure B.P] (x : ℝ)
    (hind : ∀ s, ∀ᵐ ω ∂B.P,
      Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ≤ 1) :
    rho B P x ≤ 1 := by
  have hprob : IsProbabilityMeasure (expMeasure P.ν) := isProbabilityMeasure_expMeasure hν
  have hpay0 : ∀ᵐ ω ∂B.P, 0 ≤ B.payoff P x ω :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  unfold rho
  have hinner : ∀ s, (∫ ω, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s}
      (B.payoff P x) ω ∂B.P) ≤ 1 := by
    intro s
    set g : Ω → ℝ := Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) with hg
    have hg0 : ∀ᵐ ω ∂B.P, 0 ≤ g ω := by
      filter_upwards [hpay0] with ω hω
      rw [hg, Set.indicator_apply]
      split_ifs with h
      · exact hω
      · exact le_refl 0
    have hg1 : ∀ᵐ ω ∂B.P, g ω ≤ 1 := by
      filter_upwards [hind s] with ω hω
      rw [hg]
      exact hω
    by_cases hm : AEStronglyMeasurable g B.P
    · have hint : Integrable g B.P :=
        Integrable.of_bound hm 1 (by
          filter_upwards [hg0, hg1] with ω h0 h1
          rwa [Real.norm_eq_abs, abs_of_nonneg h0])
      calc (∫ ω, g ω ∂B.P) ≤ ∫ ω, (1:ℝ) ∂B.P :=
            integral_mono_ae hint (integrable_const 1) hg1
        _ = 1 := by simp
    · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
      exact zero_le_one
  set I : ℝ → ℝ := fun s =>
    ∫ ω, Set.indicator {ω | B.tau P x ω < ENNReal.ofReal s} (B.payoff P x) ω ∂B.P with hI
  have hI0 : ∀ᵐ s ∂(expMeasure P.ν), 0 ≤ I s := Filter.Eventually.of_forall fun s => by
    rw [hI]
    refine integral_nonneg (fun ω => ?_)
    rw [Set.indicator_apply]
    split_ifs with h
    · exact (Real.exp_pos _).le
    · exact le_refl 0
  have hI1 : ∀ᵐ s ∂(expMeasure P.ν), I s ≤ 1 := Filter.Eventually.of_forall hinner
  by_cases hm : AEStronglyMeasurable I (expMeasure P.ν)
  · have hint : Integrable I (expMeasure P.ν) :=
      Integrable.of_bound hm 1 (by
        filter_upwards [hI0, hI1] with s h0 h1
        rwa [Real.norm_eq_abs, abs_of_nonneg h0])
    calc (∫ s, I s ∂(expMeasure P.ν)) ≤ ∫ s, (1:ℝ) ∂(expMeasure P.ν) :=
          integral_mono_ae hint (integrable_const 1) hI1
      _ = 1 := by simp
  · rw [MeasureTheory.integral_non_aestronglyMeasurable hm]
    exact zero_le_one

end AffineStorage.Ruin


/- ===== inlined: KillEvent.lean ===== -/


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω]

/-! # R4 bank: the kill-event construction behind `rho_zero_pos` (child `e7dbf316`)

This file banks the primitive-side half of the strict-positivity argument for
`ϱ(0) = rho B P 0 > 0`.  Everything here is stated for the model primitives only: no
regularity of paths and no measurability of the ruin time is used anywhere below.

The construction.  Fix a claim threshold `ε > 0` carrying mass (`claimLaw P (Ici ε) ≥ 1/2`;
such an `ε` exists because `Ioi 0 = ⋃ₙ Ici (1/(n+1))` is an increasing union with total mass
`∫_{Ioi 0} d = 1`, so continuity from below forces one tail to carry at least half the mass),
and set `u_ = log(1 + ε r / p) / r`, so that the deterministic flow started at capital `0`,
`ℓ_(u) = (p/r)(e^{ru} − 1)`, satisfies `ℓ_(u_) = ε` exactly and `ℓ_` is increasing.

The kill event is
`A := {0 < ε} ∩ {0 < Z(1,0)} ∩ {Z(1,0) ≤ u_} ∩ {Z(0,0) > Z(1,0)} ∩ {ε ≤ Z(3,0)} ∩ {0 < Z(1,1)}`,
i.e. the first claim arrives within `u_`, no upward jump precedes it (so the surplus at the
first claim epoch is exactly `ℓ_(Z(1,0)) − Z(3,0) ≤ ε − ε ≤ 0`), and the auxiliary positivity
coordinates hold.  On `A` the ruin time is *exactly* `ofReal (Z(1,0))`, the surplus at ruin is
`ℓ_(Z(1,0)) − Z(3,0)`, the pre-ruin left limit is `ℓ_(Z(1,0))`, and hence the penalty equals
the explicit primitive composition
`G(ω) = exp(−α·Z(1,0) + β·(ℓ_(Z(1,0)) − Z(3,0)) − γ·ℓ_(Z(1,0)))`.
All identities are pointwise closed-form computations: counting-function facts go through
`Nat.sInf` lemmas and the surplus closed form unfolds through `Finset.range` sums — the same
mechanics banked in `tau_eq_of_first_claim_ruin` (wave-1 child, accepted).

Finally `A` has positive probability: it contains the product-shaped event
`{Z(0,0) ∈ Ioi u_} ∩ {Z(1,0) ∈ Ioc 0 u_} ∩ {Z(3,0) ∈ Ici ε} ∩ {Z(1,1) ∈ Ioi 0}`, whose
probability factors through the four one-coordinate laws by `iIndepFun`
(`iIndepFun.measure_inter_preimage_eq_mul`), and each factor is strictly positive: the
exponential cdf formulas give `expMeasure λplus (Ioi u_) > 0`, `expMeasure λminus (Ioc 0 u_) > 0`,
`expMeasure λminus (Ioi 0) = 1`, and the claim-law tail carries mass `≥ 1/2` by the choice of `ε`.

What this file does NOT provide (see `GAP_MEMO_rho_zero_pos.md`): the comparison steps turning
`P(A) > 0` into `0 < rho B P 0` require integrability / a.e.-strong measurability of the
horizon-sliced penalty integrands, which unfold through `B.tau`; that layer is exactly the
registered work of the `rho_measurable` child (`49eed07d`) at level `x = 0`. -/

/-- The deterministic surplus flow started at capital `0`: `ℓ_(t) = (p/r)(e^{rt} − 1)`. -/
noncomputable def ell0 (P : Params) (t : ℝ) : ℝ := P.p / P.r * (Real.exp (P.r * t) - 1)

lemma ell0_zero (P : Params) : ell0 P 0 = 0 := by
  simp [ell0]

lemma ell0_pos (P : Params) (hS : P.Standing) {t : ℝ} (ht : 0 < t) : 0 < ell0 P t := by
  have hr : 0 < P.r := hS.2.1
  have hp : 0 < P.p := hS.1
  have h1 : (1 : ℝ) < Real.exp (P.r * t) := Real.one_lt_exp_iff.mpr (mul_pos hr ht)
  have h2 : 0 < P.p / P.r := div_pos hp hr
  show 0 < P.p / P.r * (Real.exp (P.r * t) - 1)
  exact mul_pos h2 (by linarith)

lemma ell0_le_of_le (P : Params) (hS : P.Standing) {t u : ℝ} (h : t ≤ u) :
    ell0 P t ≤ ell0 P u := by
  have hr : 0 < P.r := hS.2.1
  have hp : 0 < P.p := hS.1
  have h1 : Real.exp (P.r * t) ≤ Real.exp (P.r * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr.le)
  have h2 : 0 ≤ P.p / P.r := div_nonneg hp.le hr.le
  show P.p / P.r * (Real.exp (P.r * t) - 1) ≤ P.p / P.r * (Real.exp (P.r * u) - 1)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) h2

/-- The claim threshold horizon `u_(ε) = log(1 + ε r/p)/r`, calibrated so that `ℓ_(u_) = ε`. -/
noncomputable def u0 (P : Params) (ε : ℝ) : ℝ := Real.log (1 + ε * P.r / P.p) / P.r

lemma u0_pos (P : Params) (hS : P.Standing) {ε : ℝ} (hε : 0 < ε) : 0 < u0 P ε := by
  have hr : 0 < P.r := hS.2.1
  have hp : 0 < P.p := hS.1
  have h1 : (1 : ℝ) < 1 + ε * P.r / P.p := by linarith [div_pos (mul_pos hε hr) hp]
  have h2 : 0 < Real.log (1 + ε * P.r / P.p) := Real.log_pos h1
  show 0 < Real.log (1 + ε * P.r / P.p) / P.r
  exact div_pos h2 hr

lemma ell0_u0 (P : Params) (hS : P.Standing) {ε : ℝ} (hε : 0 < ε) : ell0 P (u0 P ε) = ε := by
  have hr : 0 < P.r := hS.2.1
  have hp : 0 < P.p := hS.1
  have hpos : 0 < 1 + ε * P.r / P.p := add_pos zero_lt_one (div_pos (mul_pos hε hr) hp)
  show P.p / P.r * (Real.exp (P.r * (Real.log (1 + ε * P.r / P.p) / P.r)) - 1) = ε
  have hred : P.r * (Real.log (1 + ε * P.r / P.p) / P.r) = Real.log (1 + ε * P.r / P.p) := by
    field_simp
  rw [hred, Real.exp_log hpos]
  field_simp
  ring

/-- The kill event: positive claim threshold, first claim within `u_`, no preceding upward
jump, claim at least `ε`, plus the auxiliary positivity coordinate making the closed-form
counting exact. -/
def KillEvent (P : Params) (B : Basis Ω) (ε : ℝ) : Set Ω :=
  {ω | 0 < ε ∧ 0 < B.Z (1, 0) ω ∧ B.Z (1, 0) ω ≤ u0 P ε ∧ B.Z (0, 0) ω > B.Z (1, 0) ω ∧
    ε ≤ B.Z (3, 0) ω ∧ 0 < B.Z (1, 1) ω}

section OnKillEvent
variable (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) (ε : ℝ) {ω : Ω}
variable (hω : ω ∈ KillEvent P B ε)
include P hS B hB ε hω

lemma eps_pos : 0 < ε := hω.1

lemma z10_pos : 0 < B.Z (1, 0) ω := hω.2.1

lemma z10_le_u0 : B.Z (1, 0) ω ≤ u0 P ε := hω.2.2.1

lemma z00_gt_z10 : B.Z (0, 0) ω > B.Z (1, 0) ω := hω.2.2.2.1

lemma z30_ge_eps : ε ≤ B.Z (3, 0) ω := hω.2.2.2.2.1

lemma z11_pos : 0 < B.Z (1, 1) ω := hω.2.2.2.2.2

/-- No upward jump has occurred by the first claim epoch: `Nup (Z(1,0)) = 0`. -/
lemma Nup_z10 : B.Nup (B.Z (1, 0) ω) ω = 0 := by
  refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
  show B.Z (1, 0) ω < B.Tup 0 ω
  simp [Basis.Tup]
  linarith [z00_gt_z10 P hS B hB ε hω]

/-- Exactly one claim has occurred by the first claim epoch: `Ndown (Z(1,0)) = 1`. -/
lemma Ndown_z10 : B.Ndown (B.Z (1, 0) ω) ω = 1 := by
  have hT1 : B.Tdown 1 ω = B.Z (1, 0) ω + B.Z (1, 1) ω := by
    simp only [Basis.Tdown, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hmem1 : (1 : ℕ) ∈ {n : ℕ | B.Z (1, 0) ω < B.Tdown n ω} := by
    show B.Z (1, 0) ω < B.Tdown 1 ω
    rw [hT1]
    linarith [z11_pos P hS B hB ε hω]
  refine le_antisymm (Nat.sInf_le hmem1) ?_
  refine Nat.le_of_not_lt (fun h => ?_)
  have h0 : B.Ndown (B.Z (1, 0) ω) ω = 0 := by omega
  have hmem : B.Ndown (B.Z (1, 0) ω) ω ∈ {n : ℕ | B.Z (1, 0) ω < B.Tdown n ω} :=
    Nat.sInf_mem ⟨1, hmem1⟩
  have hmem2 : B.Z (1, 0) ω < B.Tdown (B.Ndown (B.Z (1, 0) ω) ω) ω := hmem
  rw [h0] at hmem2
  have hT0 : B.Tdown 0 ω = B.Z (1, 0) ω := by simp [Basis.Tdown]
  rw [hT0] at hmem2
  exact lt_irrefl _ hmem2

/-- The surplus at the first claim epoch on the kill event: `X = ℓ_(Z(1,0)) − Z(3,0)`. -/
lemma X_z10 : B.X P 0 (B.Z (1, 0) ω) ω = ell0 P (B.Z (1, 0) ω) - B.Z (3, 0) ω := by
  have hT0 : B.Tdown 0 ω = B.Z (1, 0) ω := by simp [Basis.Tdown]
  unfold Basis.X
  rw [Nup_z10 P hS B hB ε hω, Ndown_z10 P hS B hB ε hω]
  simp only [Finset.sum_range_zero, Finset.sum_range_one]
  rw [hT0, sub_self, mul_zero, Real.exp_zero, one_mul]
  simp only [zero_mul, add_zero, sub_zero, zero_add]
  simp [ell0]

/-- The surplus at the first claim epoch is already non-positive on the kill event. -/
lemma X_z10_le : B.X P 0 (B.Z (1, 0) ω) ω ≤ 0 := by
  have h1 : ell0 P (B.Z (1, 0) ω) ≤ ell0 P (u0 P ε) :=
    ell0_le_of_le P hS (z10_le_u0 P hS B hB ε hω)
  have h2 : ell0 P (u0 P ε) = ε := ell0_u0 P hS (eps_pos P hS B hB ε hω)
  linarith [X_z10 P hS B hB ε hω, h1, h2, z30_ge_eps P hS B hB ε hω]

/-- On the kill event the ruin time at capital `0` is exactly the first claim epoch. -/
lemma tau_z10 : B.tau P 0 ω = ENNReal.ofReal (B.Z (1, 0) ω) := by
  refine le_antisymm ?_ ?_
  · refine (iInf_le (fun s => ⨅ (_ : 0 < s ∧ B.X P 0 s ω ≤ 0), ENNReal.ofReal s)
      (B.Z (1, 0) ω)).trans
      (iInf_le (fun _ : (0 < B.Z (1, 0) ω ∧ B.X P 0 (B.Z (1, 0) ω) ω ≤ 0) =>
        ENNReal.ofReal (B.Z (1, 0) ω)) ⟨z10_pos P hS B hB ε hω, X_z10_le P hS B hB ε hω⟩)
  · refine le_iInf fun s => le_iInf fun h => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    have hst : s < B.Z (1, 0) ω := lt_of_not_ge hlt
    have hNs : B.Nup s ω = 0 := by
      refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
      show s < B.Tup 0 ω
      simp [Basis.Tup]
      linarith [z00_gt_z10 P hS B hB ε hω]
    have hNd : B.Ndown s ω = 0 := by
      refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
      show s < B.Tdown 0 ω
      simp [Basis.Tdown]
      linarith
    have hXs : B.X P 0 s ω = ell0 P s := by
      unfold Basis.X
      rw [hNs, hNd]
      simp only [Finset.sum_range_zero, zero_mul, add_zero, sub_zero]
      simp [ell0]
    have hpos : 0 < ell0 P s := ell0_pos P hS h.1
    linarith [hXs]

lemma toReal_tau_z10 : (B.tau P 0 ω).toReal = B.Z (1, 0) ω := by
  rw [tau_z10 P hS B hB ε hω]
  exact ENNReal.toReal_ofReal (le_of_lt (z10_pos P hS B hB ε hω))

/-- No upward jump strictly before the first claim epoch on the kill event. -/
lemma NupBefore_z10 : B.NupBefore (B.Z (1, 0) ω) ω = 0 := by
  refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
  show B.Z (1, 0) ω ≤ B.Tup 0 ω
  simp [Basis.Tup]
  linarith [z00_gt_z10 P hS B hB ε hω]

/-- No claim strictly before the first claim epoch on the kill event. -/
lemma NdownBefore_z10 : B.NdownBefore (B.Z (1, 0) ω) ω = 0 := by
  refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
  show B.Z (1, 0) ω ≤ B.Tdown 0 ω
  simp [Basis.Tdown]

/-- The pre-ruin left limit at ruin on the kill event equals the flow value at the first
claim epoch: `X_{τ-} = ℓ_(Z(1,0))`. -/
lemma Xminus_z10 : B.Xminus P 0 (B.Z (1, 0) ω) ω = ell0 P (B.Z (1, 0) ω) := by
  unfold Basis.Xminus
  rw [NupBefore_z10 P hS B hB ε hω, NdownBefore_z10 P hS B hB ε hω]
  simp only [Finset.sum_range_zero, zero_mul, add_zero, sub_zero]
  simp [ell0]

/-- On the kill event the penalty is the explicit primitive composition `G`. -/
lemma payoff_z10 :
    B.payoff P 0 ω =
      Real.exp (-(P.α * B.Z (1, 0) ω) + P.β * (ell0 P (B.Z (1, 0) ω) - B.Z (3, 0) ω)
        - P.γ * ell0 P (B.Z (1, 0) ω)) := by
  unfold Basis.payoff
  rw [toReal_tau_z10 P hS B hB ε hω, X_z10 P hS B hB ε hω, Xminus_z10 P hS B hB ε hω]

end OnKillEvent

end AffineStorage.Ruin


/- ===== inlined: KillEventMeasure.lean ===== -/


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! # R4 bank, measure half: the kill event carries positive probability

Everything below stays inside the primitive/law layer: exponential-law interval masses via the
CDF formulas (`cdf_expMeasure_eq`, `cdf_expMeasure_eq_lintegral`,
`lintegral_exponentialPDF_eq_antiDeriv`), the claim-law total mass via the bridge
`integral_eq_lintegral_of_nonneg_ae`, continuity from below via `Monotone.measure_iUnion`, and
the four-coordinate factorization via `iIndepFun.measure_inter_preimage_eq_mul`.  No ruin-time
measurability and no path regularity enters. -/

/-- The exponential law charges nothing below `0`: `expMeasure r (Iic 0) = 0`. -/
lemma expMeasure_Iic_zero (r : ℝ) (hr : 0 < r) : expMeasure r (Set.Iic (0 : ℝ)) = 0 := by
  haveI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hne : (expMeasure r) (Set.Iic (0 : ℝ)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (by rw [measure_univ]; exact ENNReal.one_lt_top))
  have hz : ENNReal.toReal ((expMeasure r) (Set.Iic (0 : ℝ))) = 0 := by
    calc ENNReal.toReal ((expMeasure r) (Set.Iic (0 : ℝ)))
      _ = cdf (expMeasure r) (0 : ℝ) := by rw [← measureReal_def, ← cdf_eq_real]
      _ = ENNReal.toReal (∫⁻ y in Set.Iic (0 : ℝ), exponentialPDF r y) :=
        cdf_expMeasure_eq_lintegral hr 0
      _ = ENNReal.toReal (ENNReal.ofReal (if 0 ≤ (0 : ℝ) then 1 - Real.exp (-(r * 0)) else 0)) := by
        rw [lintegral_exponentialPDF_eq_antiDeriv hr 0]
      _ = 0 := by simp [Real.exp_zero]
  exact Or.resolve_right ((ENNReal.toReal_eq_zero_iff _).mp hz) hne

/-- Upper exponential tail: `expMeasure r (Ioi x) > 0` for every `x ≥ 0`. -/
lemma expMeasure_Ioi_pos (r : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    0 < expMeasure r (Set.Ioi x) := by
  haveI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have huni : Set.Iic x ∪ Set.Ioi x = Set.univ := by ext y; simp
  have hdis : Disjoint (Set.Iic x) (Set.Ioi x) := by
    refine Set.disjoint_left.mpr (fun y hy1 hy2 => ?_)
    simp only [Set.mem_Iic, Set.mem_Ioi] at hy1 hy2
    linarith
  have hsum : (expMeasure r) (Set.Iic x) + (expMeasure r) (Set.Ioi x) = 1 := by
    have h := measure_union (μ := expMeasure r) hdis measurableSet_Ioi
    rw [huni, measure_univ] at h
    exact h.symm
  have hlt : (expMeasure r) (Set.Iic x) < 1 := by
    have hne : (expMeasure r) (Set.Iic x) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by rw [measure_univ]; exact ENNReal.one_lt_top))
    have htr : ENNReal.toReal ((expMeasure r) (Set.Iic x)) = 1 - Real.exp (-(r * x)) := by
      rw [← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq hr x]
      simp [hx]
    rw [← ENNReal.ofReal_toReal hne, htr]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    linarith [Real.exp_pos (-(r * x))]
  by_contra hz
  have hz' : (expMeasure r) (Set.Ioi x) = 0 := le_antisymm (not_lt.mp hz) bot_le
  rw [hz', add_zero] at hsum
  rw [hsum] at hlt
  exact lt_irrefl _ hlt

/-- Exponential middle interval: `expMeasure r (Ioc 0 x) > 0` for every `x > 0`. -/
lemma expMeasure_Ioc_pos (r : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    0 < expMeasure r (Set.Ioc 0 x) := by
  haveI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have huni : Set.Iic 0 ∪ Set.Ioc 0 x = Set.Iic x := by
    ext y
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro (h | ⟨h1, h2⟩) <;> linarith
    · intro h
      by_cases hy : y ≤ 0
      · exact Or.inl hy
      · exact Or.inr ⟨by linarith, h⟩
  have hdis : Disjoint (Set.Iic 0) (Set.Ioc 0 x) := by
    refine Set.disjoint_left.mpr (fun y hy1 hy2 => ?_)
    simp only [Set.mem_Iic, Set.mem_Ioc] at hy1 hy2
    linarith
  have hmu0 : expMeasure r (Set.Iic 0) = 0 := expMeasure_Iic_zero r hr
  have hIx : expMeasure r (Set.Iic x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
    have hne : (expMeasure r) (Set.Iic x) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by rw [measure_univ]; exact ENNReal.one_lt_top))
    rw [← ENNReal.ofReal_toReal hne, ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq hr x]
    simp [hx.le]
  have hsum : (expMeasure r) (Set.Iic x) = (expMeasure r) (Set.Ioc 0 x) := by
    have h := measure_union (μ := expMeasure r) hdis measurableSet_Ioc
    rw [huni, hmu0, zero_add] at h
    exact h
  rw [hIx] at hsum
  rw [← hsum]
  exact ENNReal.ofReal_pos.mpr (by
    have h1 : Real.exp (-(r * x)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [mul_pos hr hx])
    linarith)

/-- Total claim mass: `claimLaw P (Ioi 0) = 1`, via the Bochner–lintegral bridge for the
nonnegative density and the standing hypothesis `∫_{Ioi 0} d = 1`. -/
lemma claimLaw_Ioi (P : Params) (hS : P.Standing) : P.claimLaw (Set.Ioi (0 : ℝ)) = 1 := by
  have hdmeas : Measurable P.d := hS.2.2.2.2.2.2.2.2.2.1
  have hdpos : ∀ y, 0 ≤ P.d y := hS.2.2.2.2.2.2.2.2.2.2.1
  have hdint : ∫ y in Set.Ioi 0, P.d y = 1 := hS.2.2.2.2.2.2.2.2.2.2.2.2
  have hbridge : (∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (P.d y))
      = ENNReal.ofReal (∫ y in Set.Ioi (0:ℝ), P.d y) := by
    have h1 : ∫ y in Set.Ioi (0:ℝ), P.d y =
        ENNReal.toReal (∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (P.d y)) :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hdpos)
        (hdmeas.aestronglyMeasurable.restrict)
    have h2 : ENNReal.toReal (∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (P.d y)) = 1 := by
      rw [← h1, hdint]
    have hne : (∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (P.d y)) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.toReal_top] at h2
      exact one_ne_zero h2.symm
    rw [← ENNReal.ofReal_toReal hne, h2, hdint]
  calc P.claimLaw (Set.Ioi (0:ℝ))
    _ = volume.withDensity (fun y => ENNReal.ofReal (P.d y)) (Set.Ioi 0) := rfl
    _ = ∫⁻ y in Set.Ioi (0:ℝ), ENNReal.ofReal (P.d y) := withDensity_apply _ measurableSet_Ioi
    _ = ENNReal.ofReal (∫ y in Set.Ioi (0:ℝ), P.d y) := hbridge
    _ = 1 := by rw [hdint, ENNReal.ofReal_one]

/-- Some claim threshold `ε > 0` carries at least half the claim mass: the increasing union
`Ioi 0 = ⋃ₙ Ici (1/(n+1))` forces one tail to carry mass `≥ 1/2` (continuity from below plus
total mass `1`). -/
lemma exists_eps_mass (P : Params) (hS : P.Standing) :
    ∃ ε > 0, (1 / 2 : ℝ≥0∞) ≤ P.claimLaw (Set.Ici ε) := by
  have hunion : Set.Ioi (0:ℝ) = ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 : ℝ) / y < n := exists_nat_gt (1 / y)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simp only [Set.mem_Ici]
      have hy0 : (0:ℝ) < y := hy
      have hyn : (0:ℝ) < (n:ℝ) := by
        by_contra h
        push_neg at h
        have : (1:ℝ)/y < 0 := by linarith
        linarith [div_pos zero_lt_one hy0]
      have hstep1 : (1:ℝ) / ((n:ℝ) + 1) ≤ 1 / (n:ℝ) :=
        one_div_le_one_div_of_le hyn (by linarith)
      have hstep2 : (1:ℝ) / (n:ℝ) < y := by
        rw [div_lt_iff₀ hyn, mul_comm]
        exact (div_lt_iff₀ hy0).mp hn
      linarith
    · intro hy
      simp only [Set.mem_iUnion, Set.mem_Ici] at hy
      obtain ⟨n, hn⟩ := hy
      simp only [Set.mem_Ioi]
      have hpos : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
      linarith
  have hmono : Monotone (fun n : ℕ => Set.Ici (1 / ((n:ℝ)+1))) := by
    intro n m hnm y hy
    simp only [Set.mem_Ici] at hy ⊢
    have h1 : (1:ℝ)/((m:ℝ)+1) ≤ 1/((n:ℝ)+1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hnmc : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hnm
      linarith
    linarith
  have hcont := hmono.measure_iUnion (μ := P.claimLaw)
  rw [← hunion, claimLaw_Ioi P hS] at hcont
  by_contra hno
  push_neg at hno
  have hle : ∀ n : ℕ, (P.claimLaw) (Set.Ici (1/((n:ℝ)+1))) ≤ 1/2 :=
    fun n => (hno _ (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))).le
  have hsup : (⨆ n : ℕ, (P.claimLaw) (Set.Ici (1/((n:ℝ)+1)))) ≤ 1/2 := iSup_le hle
  rw [← hcont] at hsup
  exact absurd hsup (by norm_num)

/-- The four-coordinate factor sets used by the independence computation. -/
noncomputable def factorSets (P : Params) (ε : ℝ) : Fin 4 × ℕ → Set ℝ := fun i =>
  if i = (0, 0) then Set.Ioi (u0 P ε)
  else if i = (1, 0) then Set.Ioc 0 (u0 P ε)
  else if i = (3, 0) then Set.Ici ε
  else if i = (1, 1) then Set.Ioi 0
  else Set.univ

lemma factorSets_00 (P : Params) (ε : ℝ) : factorSets P ε (0, 0) = Set.Ioi (u0 P ε) := by
  simp [factorSets]

lemma factorSets_10 (P : Params) (ε : ℝ) : factorSets P ε (1, 0) = Set.Ioc 0 (u0 P ε) := by
  simp [factorSets]

lemma factorSets_30 (P : Params) (ε : ℝ) : factorSets P ε (3, 0) = Set.Ici ε := by
  simp [factorSets]

lemma factorSets_11 (P : Params) (ε : ℝ) : factorSets P ε (1, 1) = Set.Ioi 0 := by
  simp [factorSets]

/-- The factorized product event sits inside the kill event. -/
lemma killEvent_subset_factor (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P)
    {ε : ℝ} (hε : 0 < ε) :
    (⋂ i ∈ ({(0, 0), (1, 0), (3, 0), (1, 1)} : Finset (Fin 4 × ℕ)),
      B.Z i ⁻¹' factorSets P ε i) ⊆ KillEvent P B ε := by
  intro ω hω
  have h00 : B.Z (0, 0) ω ∈ factorSets P ε (0, 0) := Set.mem_iInter₂.mp hω (0, 0) (by simp)
  have h10 : B.Z (1, 0) ω ∈ factorSets P ε (1, 0) := Set.mem_iInter₂.mp hω (1, 0) (by simp)
  have h30 : B.Z (3, 0) ω ∈ factorSets P ε (3, 0) := Set.mem_iInter₂.mp hω (3, 0) (by simp)
  have h11 : B.Z (1, 1) ω ∈ factorSets P ε (1, 1) := Set.mem_iInter₂.mp hω (1, 1) (by simp)
  rw [factorSets_00] at h00
  rw [factorSets_10] at h10
  rw [factorSets_30] at h30
  rw [factorSets_11] at h11
  simp only [Set.mem_Ioi, Set.mem_Ioc, Set.mem_Ici] at h00 h10 h30 h11
  simp only [KillEvent, Set.mem_ofPred_eq]
  refine ⟨hε, h10.1, h10.2, ?_, h30, h11⟩
  linarith

/-- The factorized product event has probability equal to the product of the four one-coordinate
law masses, by `iIndepFun`. -/
lemma factor_prob (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) {ε : ℝ} :
    B.P (⋂ i ∈ ({(0, 0), (1, 0), (3, 0), (1, 1)} : Finset (Fin 4 × ℕ)),
      B.Z i ⁻¹' factorSets P ε i)
    = (expMeasure P.lamPlus (Set.Ioi (u0 P ε)))
      * (expMeasure P.lamMinus (Set.Ioc 0 (u0 P ε)))
      * (P.claimLaw (Set.Ici ε))
      * (expMeasure P.lamMinus (Set.Ioi 0)) := by
  obtain ⟨hprob, hmeas, hind, hl0, hl1, hl2, hl3⟩ := hB
  have Hsets : ∀ i ∈ ({(0, 0), (1, 0), (3, 0), (1, 1)} : Finset (Fin 4 × ℕ)),
      MeasurableSet (factorSets P ε i) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [factorSets_00]; exact measurableSet_Ioi
    · rw [factorSets_10]; exact measurableSet_Ioc
    · rw [factorSets_30]; exact measurableSet_Ici
    · rw [factorSets_11]; exact measurableSet_Ioi
  have hfac := hind.measure_inter_preimage_eq_mul _ Hsets
  rw [hfac]
  have hS : ({(0, 0), (1, 0), (3, 0), (1, 1)} : Finset (Fin 4 × ℕ)) =
      insert (0,0) (insert (1,0) (insert (3,0) {(1,1)})) := rfl
  rw [hS, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [factorSets_00, factorSets_10, factorSets_30, factorSets_11]
  rw [← Measure.map_apply (hmeas (0,0)) measurableSet_Ioi, hl0 0,
      ← Measure.map_apply (hmeas (1,0)) measurableSet_Ioc, hl1 0,
      ← Measure.map_apply (hmeas (3,0)) measurableSet_Ici, hl3 0,
      ← Measure.map_apply (hmeas (1,1)) measurableSet_Ioi, hl1 1]
  ring

/-- **Main banked fact**: the kill event carries strictly positive probability. -/
theorem killEvent_pos (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) :
    ∃ ε > 0, 0 < B.P (KillEvent P B ε) := by
  obtain ⟨ε, hε, hmass⟩ := exists_eps_mass P hS
  refine ⟨ε, hε, ?_⟩
  have hsub := killEvent_subset_factor P hS B hB hε
  have hfac := factor_prob P hS B hB (ε := ε)
  have hf1 : 0 < expMeasure P.lamPlus (Set.Ioi (u0 P ε)) :=
    expMeasure_Ioi_pos P.lamPlus hS.2.2.1 (u0_pos P hS hε).le
  have hf2 : 0 < expMeasure P.lamMinus (Set.Ioc 0 (u0 P ε)) :=
    expMeasure_Ioc_pos P.lamMinus hS.2.2.2.1 (u0_pos P hS hε)
  have hf3 : 0 < P.claimLaw (Set.Ici ε) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) hmass
  have hf4 : 0 < expMeasure P.lamMinus (Set.Ioi (0:ℝ)) := by
    haveI : IsProbabilityMeasure (expMeasure P.lamMinus) :=
      isProbabilityMeasure_expMeasure hS.2.2.2.1
    have huni : Set.Iic (0:ℝ) ∪ Set.Ioi (0:ℝ) = Set.univ := by ext y; simp
    have hdis : Disjoint (Set.Iic (0:ℝ)) (Set.Ioi (0:ℝ)) := by
      refine Set.disjoint_left.mpr (fun y hy1 hy2 => ?_)
      simp only [Set.mem_Iic, Set.mem_Ioi] at hy1 hy2
      linarith
    have hsum := measure_union (μ := expMeasure P.lamMinus) hdis measurableSet_Ioi
    rw [huni, measure_univ, expMeasure_Iic_zero P.lamMinus hS.2.2.2.1, zero_add] at hsum
    rw [← hsum]
    exact zero_lt_one
  have hpos : 0 < B.P (⋂ i ∈ ({(0, 0), (1, 0), (3, 0), (1, 1)} : Finset (Fin 4 × ℕ)),
      B.Z i ⁻¹' factorSets P ε i) := by
    rw [hfac]
    positivity
  exact lt_of_lt_of_le hpos (measure_mono hsub)

end AffineStorage.Ruin


/- ===== inlined: WP2_smoke.lean ===== -/


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal
open AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! WP-2 smoke (wave2/wp0_fresh).  Near-free instantiation of wave-1's
`affRuin2_tendsto` at `i = 1` (claim epochs `Tdown`) and `i = 0` (upward epochs
`Tup`).  This is the local-finiteness / epoch-divergence asset for the countable
claim-epoch reformulation of the ruin time. -/

/-- Claim epochs diverge almost surely: `forall b, exists n, b < Tdown n`. -/
lemma tdown_tendsto_atTop_wp2 (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) :
    ∀ᵐ ω ∂B.P, ∀ b : ℝ, ∃ n : ℕ, b < B.Tdown n ω := by
  obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
  have h := affRuin2_tendsto B hprob hm hind P.lamMinus hS.2.2.2.1 (1 : Fin 4) h1
  simpa only [Basis.Tdown] using h

/-- Upward epochs diverge almost surely: `forall b, exists n, b < Tup n`. -/
lemma tup_tendsto_atTop_wp2 (P : Params) (hS : P.Standing) (B : Basis Ω) (hB : B.IsValid P) :
    ∀ᵐ ω ∂B.P, ∀ b : ℝ, ∃ n : ℕ, b < B.Tup n ω := by
  obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
  have h := affRuin2_tendsto B hprob hm hind P.lamPlus hS.2.2.1 (0 : Fin 4) h0
  simpa only [Basis.Tup] using h


/- ===== inlined: WP1_joint.lean ===== -/


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! WP-1 (wave2/wp0_fresh): joint measurability in `(t, ω)` of the surplus path and
its left limit, at any capital `x`.  Built on wave-1's banked, axiom-clean
`Measurability.lean` helpers: `measurable_sInf_set` and
`measurable_sum_range_of_measurable` are stated over an arbitrary measurable
space, so they instantiate at `ℝ × Ω`.  The product measurable space is the
default one, and `fst`/`snd` are measurable. -/

/-- The up-epoch map `(t, ω) ↦ Tup n ω` is measurable. -/
lemma Tup_joint_measurable_wp2 (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) (n : ℕ) :
    Measurable (fun p : ℝ × Ω => B.Tup n p.2) :=
  (measurable_Tup B hZ n).comp measurable_snd

/-- The down-epoch map `(t, ω) ↦ Tdown n ω` is measurable. -/
lemma Tdown_joint_measurable_wp2 (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) (n : ℕ) :
    Measurable (fun p : ℝ × Ω => B.Tdown n p.2) :=
  (measurable_Tdown B hZ n).comp measurable_snd

/-- Joint measurability of the up-jump count. -/
lemma Nup_joint_measurable_wp2 (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) :
    Measurable (fun p : ℝ × Ω => B.Nup p.1 p.2) := by
  change Measurable (fun p : ℝ × Ω => sInf {m : ℕ | p.1 < B.Tup m p.2})
  refine measurable_sInf_set (Ω := ℝ × Ω) (fun m => {p : ℝ × Ω | p.1 < B.Tup m p.2}) ?_
  intro m
  exact measurableSet_lt measurable_fst (Tup_joint_measurable_wp2 B hZ m)

/-- Joint measurability of the claim count. -/
lemma Ndown_joint_measurable_wp2 (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) :
    Measurable (fun p : ℝ × Ω => B.Ndown p.1 p.2) := by
  change Measurable (fun p : ℝ × Ω => sInf {m : ℕ | p.1 < B.Tdown m p.2})
  refine measurable_sInf_set (Ω := ℝ × Ω) (fun m => {p : ℝ × Ω | p.1 < B.Tdown m p.2}) ?_
  intro m
  exact measurableSet_lt measurable_fst (Tdown_joint_measurable_wp2 B hZ m)

/-- Joint measurability of the strict-before up-jump count. -/
lemma NupBefore_joint_measurable_wp2 (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) :
    Measurable (fun p : ℝ × Ω => B.NupBefore p.1 p.2) := by
  change Measurable (fun p : ℝ × Ω => sInf {m : ℕ | p.1 ≤ B.Tup m p.2})
  refine measurable_sInf_set (Ω := ℝ × Ω) (fun m => {p : ℝ × Ω | p.1 ≤ B.Tup m p.2}) ?_
  intro m
  exact measurableSet_le measurable_fst (Tup_joint_measurable_wp2 B hZ m)

/-- Joint measurability of the strict-before claim count. -/
lemma NdownBefore_joint_measurable_wp2 (B : Basis Ω) (hZ : ∀ k, Measurable (B.Z k)) :
    Measurable (fun p : ℝ × Ω => B.NdownBefore p.1 p.2) := by
  change Measurable (fun p : ℝ × Ω => sInf {m : ℕ | p.1 ≤ B.Tdown m p.2})
  refine measurable_sInf_set (Ω := ℝ × Ω) (fun m => {p : ℝ × Ω | p.1 ≤ B.Tdown m p.2}) ?_
  intro m
  exact measurableSet_le measurable_fst (Tdown_joint_measurable_wp2 B hZ m)

/-- The surplus path is jointly measurable in `(t, ω)`, for any capital `x`. -/
lemma X_joint_measurable_gen_wp2 (B : Basis Ω) (P : Params) (hZ : ∀ k, Measurable (B.Z k)) (x : ℝ) :
    Measurable (fun p : ℝ × Ω => B.X P x p.1 p.2) := by
  have hG2 : ∀ n : ℕ, Measurable (fun p : ℝ × Ω =>
      Real.exp (P.r * (p.1 - B.Tup n p.2)) * B.Z (2, n) p.2) := by
    intro n
    exact (Real.measurable_exp.comp ((measurable_const : Measurable (fun p : ℝ × Ω => P.r)).mul
      (measurable_fst.sub (Tup_joint_measurable_wp2 B hZ n)))).mul
      ((hZ (2, n)).comp measurable_snd)
  have hG3 : ∀ n : ℕ, Measurable (fun p : ℝ × Ω =>
      Real.exp (P.r * (p.1 - B.Tdown n p.2)) * B.Z (3, n) p.2) := by
    intro n
    exact (Real.measurable_exp.comp ((measurable_const : Measurable (fun p : ℝ × Ω => P.r)).mul
      (measurable_fst.sub (Tdown_joint_measurable_wp2 B hZ n)))).mul
      ((hZ (3, n)).comp measurable_snd)
  have hbase : Measurable (fun p : ℝ × Ω =>
      x * Real.exp (P.r * p.1) + P.p / P.r * (Real.exp (P.r * p.1) - 1)) := by
    exact ((measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const : Measurable (fun p : ℝ × Ω => P.r)).mul measurable_fst))).add
      ((measurable_const : Measurable (fun p : ℝ × Ω => P.p / P.r)).mul
        ((Real.measurable_exp.comp ((measurable_const : Measurable (fun p : ℝ × Ω => P.r)).mul
          measurable_fst)).sub measurable_const)))
  have h1 : Measurable (fun p : ℝ × Ω => ∑ n ∈ Finset.range (B.Nup p.1 p.2),
      Real.exp (P.r * (p.1 - B.Tup n p.2)) * B.Z (2, n) p.2) :=
    measurable_sum_range_of_measurable (Ω := ℝ × Ω) (fun p => B.Nup p.1 p.2)
      (Nup_joint_measurable_wp2 B hZ) _ hG2
  have h2 : Measurable (fun p : ℝ × Ω => ∑ n ∈ Finset.range (B.Ndown p.1 p.2),
      Real.exp (P.r * (p.1 - B.Tdown n p.2)) * B.Z (3, n) p.2) :=
    measurable_sum_range_of_measurable (Ω := ℝ × Ω) (fun p => B.Ndown p.1 p.2)
      (Ndown_joint_measurable_wp2 B hZ) _ hG3
  convert (hbase.add h1).sub h2 using 1
  funext p
  simp [Basis.X]

/-- The left limit is jointly measurable in `(t, ω)`, for any capital `x`. -/
lemma Xminus_joint_measurable_gen_wp2 (B : Basis Ω) (P : Params) (hZ : ∀ k, Measurable (B.Z k)) (x : ℝ) :
    Measurable (fun p : ℝ × Ω => B.Xminus P x p.1 p.2) := by
  have hG2 : ∀ n : ℕ, Measurable (fun p : ℝ × Ω =>
      Real.exp (P.r * (p.1 - B.Tup n p.2)) * B.Z (2, n) p.2) := by
    intro n
    exact (Real.measurable_exp.comp ((measurable_const : Measurable (fun p : ℝ × Ω => P.r)).mul
      (measurable_fst.sub (Tup_joint_measurable_wp2 B hZ n)))).mul
      ((hZ (2, n)).comp measurable_snd)
  have hG3 : ∀ n : ℕ, Measurable (fun p : ℝ × Ω =>
      Real.exp (P.r * (p.1 - B.Tdown n p.2)) * B.Z (3, n) p.2) := by
    intro n
    exact (Real.measurable_exp.comp ((measurable_const : Measurable (fun p : ℝ × Ω => P.r)).mul
      (measurable_fst.sub (Tdown_joint_measurable_wp2 B hZ n)))).mul
      ((hZ (3, n)).comp measurable_snd)
  have hbase : Measurable (fun p : ℝ × Ω =>
      x * Real.exp (P.r * p.1) + P.p / P.r * (Real.exp (P.r * p.1) - 1)) := by
    exact ((measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const : Measurable (fun p : ℝ × Ω => P.r)).mul measurable_fst))).add
      ((measurable_const : Measurable (fun p : ℝ × Ω => P.p / P.r)).mul
        ((Real.measurable_exp.comp ((measurable_const : Measurable (fun p : ℝ × Ω => P.r)).mul
          measurable_fst)).sub measurable_const)))
  have h1 : Measurable (fun p : ℝ × Ω => ∑ n ∈ Finset.range (B.NupBefore p.1 p.2),
      Real.exp (P.r * (p.1 - B.Tup n p.2)) * B.Z (2, n) p.2) :=
    measurable_sum_range_of_measurable (Ω := ℝ × Ω) (fun p => B.NupBefore p.1 p.2)
      (NupBefore_joint_measurable_wp2 B hZ) _ hG2
  have h2 : Measurable (fun p : ℝ × Ω => ∑ n ∈ Finset.range (B.NdownBefore p.1 p.2),
      Real.exp (P.r * (p.1 - B.Tdown n p.2)) * B.Z (3, n) p.2) :=
    measurable_sum_range_of_measurable (Ω := ℝ × Ω) (fun p => B.NdownBefore p.1 p.2)
      (NdownBefore_joint_measurable_wp2 B hZ) _ hG3
  convert (hbase.add h1).sub h2 using 1
  funext p
  simp [Basis.Xminus]

/-- H1 at capital 0: the joint-surplus deliverable consumed by the R4 comparison layer. -/
lemma X_joint_measurable_zero_wp2 (P : Params) (B : Basis Ω) (hB : B.IsValid P) :
    Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2) :=
  X_joint_measurable_gen_wp2 B P hB.2.1 0

/-- H1 (Xminus) at capital 0. -/
lemma Xminus_joint_measurable_zero_wp2 (P : Params) (B : Basis Ω) (hB : B.IsValid P) :
    Measurable (fun p : ℝ × Ω => B.Xminus P 0 p.1 p.2) :=
  Xminus_joint_measurable_gen_wp2 B P hB.2.1 0

end AffineStorage.Ruin


/- ===== inlined: WP3_tau.lean ===== -/


set_option maxHeartbeats 400000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! WP-3/WP-5 (wave2/wp0_fresh): countable-epoch reformulation of the ruin time
and ray measurability.  Part A is an everywhere identity; Part B is the flow
positivity lemma on intervals with no claim; Part C assembles the a.e. claim
representation; Part D delivers AEMeasurable/AEStronglyMeasurable of `tau P 0`. -/

/-! ### Part A: everywhere ray characterization -/

/-- `tau < ofReal s` iff there is a witness time `t ∈ (0, s)` with `X_t ≤ 0`. -/
lemma tau_lt_iff_exists_wp2 (B : Basis Ω) (P : Params) (x : ℝ) (s : ℝ) (hs : 0 < s) (ω : Ω) :
    B.tau P x ω < ENNReal.ofReal s ↔ ∃ t : ℝ, 0 < t ∧ t < s ∧ B.X P x t ω ≤ 0 := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hbound : ENNReal.ofReal s ≤ B.tau P x ω := by
      rw [Basis.tau]
      refine le_iInf (fun t => ?_)
      refine le_iInf (fun ht : 0 < t ∧ B.X P x t ω ≤ 0 => ?_)
      exact ENNReal.ofReal_le_ofReal (by
        by_contra hts
        exact absurd ht.2 (not_le_of_gt (hno t ht.1 (lt_of_not_ge hts))))
    exact (not_lt_of_ge hbound) hlt
  · rintro ⟨t, ht0, hts, hXt⟩
    have hle : B.tau P x ω ≤ ENNReal.ofReal t := by
      rw [Basis.tau]
      exact (iInf_le (fun t => ⨅ (_ : 0 < t ∧ B.X P x t ω ≤ 0), ENNReal.ofReal t) t).trans
        (iInf_le (fun _ : (0 < t ∧ B.X P x t ω ≤ 0) => ENNReal.ofReal t) ⟨ht0, hXt⟩)
    exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hs).2 hts)

/-! ### Part B: flow positivity on an interval with no claim -/

/-- With no claim in `(tm, t]`, the surplus at `t` exceeds the deterministic flow of
the surplus at `tm`: `X_t > X_tm · exp(r(t−tm))`.  Upward jumps only add positive terms,
the flow contributes `(p/r)(exp(rΔ)−1) > 0`, and claims are absent. -/
lemma X_gt_flow_of_no_claim_wp2 (P : Params) (hS : P.Standing) (B : Basis Ω) (x : ℝ) (ω : Ω)
    (hz2 : ∀ n, 0 < B.Z (2, n) ω) (hu : ∀ b, ∃ n, b < B.Tup n ω)
    (tm t : ℝ) (htm : tm < t) (hno : B.Ndown t ω = B.Ndown tm ω) :
    B.X P x tm ω * Real.exp (P.r * (t - tm)) < B.X P x t ω := by
  have hp : 0 < P.p := hS.1
  have hr : 0 < P.r := hS.2.1
  have hDelta : 0 < t - tm := sub_pos.mpr htm
  have hEpos : 0 < Real.exp (P.r * (t - tm)) := Real.exp_pos _
  have hflowpos : 0 < P.p / P.r * (Real.exp (P.r * (t - tm)) - 1) := by
    exact mul_pos (div_pos hp hr) (by
      have : 1 < Real.exp (P.r * (t - tm)) := Real.one_lt_exp_iff.mpr (mul_pos hr hDelta)
      linarith)
  have hmem_t : t < B.Tup (B.Nup t ω) ω := by
    simpa only [Basis.Nup, Basis.Tup] using (affRuin2_cnt_mem hu t)
  have hNup_le : B.Nup tm ω ≤ B.Nup t ω := by
    exact Nat.sInf_le (show tm < B.Tup (B.Nup t ω) ω by linarith)
  let E : ℝ := Real.exp (P.r * (t - tm))
  let f2 : ℕ → ℝ := fun n => Real.exp (P.r * (t - B.Tup n ω)) * B.Z (2, n) ω
  let f2m : ℕ → ℝ := fun n => Real.exp (P.r * (tm - B.Tup n ω)) * B.Z (2, n) ω
  let f3 : ℕ → ℝ := fun n => Real.exp (P.r * (t - B.Tdown n ω)) * B.Z (3, n) ω
  let f3m : ℕ → ℝ := fun n => Real.exp (P.r * (tm - B.Tdown n ω)) * B.Z (3, n) ω
  have hexp1 : Real.exp (P.r * t) = Real.exp (P.r * tm) * E := by
    dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have hexp2' : ∀ n, Real.exp (P.r * (t - B.Tup n ω)) = Real.exp (P.r * (tm - B.Tup n ω)) * E := by
    intro n; dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have hexp3' : ∀ n, Real.exp (P.r * (t - B.Tdown n ω)) = Real.exp (P.r * (tm - B.Tdown n ω)) * E := by
    intro n; dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have hexp2 : ∀ n, f2 n = f2m n * E := by
    intro n; dsimp [f2, f2m]; rw [hexp2' n]; ring
  have hexp3 : ∀ n, f3 n = f3m n * E := by
    intro n; dsimp [f3, f3m]; rw [hexp3' n]; ring
  have hsum2m : (∑ n ∈ Finset.range (B.Nup tm ω), f2m n) * E =
      ∑ n ∈ Finset.range (B.Nup tm ω), f2 n := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hexp2 n]
  have hsum3m : (∑ n ∈ Finset.range (B.Ndown tm ω), f3m n) * E =
      ∑ n ∈ Finset.range (B.Ndown tm ω), f3 n := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hexp3 n]
  have hsum2diff : (∑ n ∈ Finset.range (B.Nup t ω), f2 n) =
      (∑ n ∈ Finset.range (B.Nup tm ω), f2 n) +
        ∑ n ∈ (Finset.range (B.Nup t ω)).filter (fun n => B.Nup tm ω ≤ n), f2 n := by
    have h := Finset.sum_range_sub_sum_range (f := f2) hNup_le
    linarith
  have hsum2tail_nonneg : 0 ≤ ∑ n ∈ (Finset.range (B.Nup t ω)).filter (fun n => B.Nup tm ω ≤ n), f2 n := by
    refine Finset.sum_nonneg (fun n hn => ?_)
    dsimp [f2]
    exact (mul_pos (Real.exp_pos _) (hz2 n)).le
  rw [Basis.X, Basis.X]
  rw [hno]
  change x * Real.exp (P.r * t) + P.p / P.r * (Real.exp (P.r * t) - 1) +
      (∑ n ∈ Finset.range (B.Nup t ω), f2 n) - (∑ n ∈ Finset.range (B.Ndown tm ω), f3 n) >
    (x * Real.exp (P.r * tm) + P.p / P.r * (Real.exp (P.r * tm) - 1) +
      (∑ n ∈ Finset.range (B.Nup tm ω), f2m n) - (∑ n ∈ Finset.range (B.Ndown tm ω), f3m n)) * E
  have hmain : x * Real.exp (P.r * t) + P.p / P.r * (Real.exp (P.r * t) - 1) +
      (∑ n ∈ Finset.range (B.Nup t ω), f2 n) - (∑ n ∈ Finset.range (B.Ndown tm ω), f3 n) =
    (x * Real.exp (P.r * tm) + P.p / P.r * (Real.exp (P.r * tm) - 1) +
      (∑ n ∈ Finset.range (B.Nup tm ω), f2m n) - (∑ n ∈ Finset.range (B.Ndown tm ω), f3m n)) * E
      + P.p / P.r * (E - 1) +
        ∑ n ∈ (Finset.range (B.Nup t ω)).filter (fun n => B.Nup tm ω ≤ n), f2 n := by
    rw [hexp1, hsum2diff]
    rw [sub_mul, add_mul, add_mul]
    rw [hsum2m, hsum3m]
    ring
  rw [hmain]
  linarith [hflowpos, hsum2tail_nonneg]

/-! ### Part C: attainment at a claim epoch (a.e.) -/

/-- At time `0` the surplus is `0` (pointwise, no path assumptions needed). -/
lemma X_zero_eq_wp2 (B : Basis Ω) (P : Params) (ω : Ω)
    (hz0 : ∀ n, 0 < B.Z (0, n) ω) (hz1 : ∀ n, 0 < B.Z (1, n) ω) :
    B.X P 0 0 ω = 0 := by
  have hNup0 : B.Nup 0 ω = 0 := by
    refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
    simpa [Basis.Tup] using hz0 0
  have hNdown0 : B.Ndown 0 ω = 0 := by
    refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
    simpa [Basis.Tdown] using hz1 0
  unfold Basis.X
  rw [hNup0, hNdown0]
  simp

/-- On the locally-finite positive-primitive paths, any witness time with `X_s ≤ 0`
has an earlier-or-equal downward claim epoch with `X ≤ 0`. -/
lemma claim_attainment_wp2 (P : Params) (hS : P.Standing) (B : Basis Ω) (ω : Ω)
    (hz0 : ∀ n, 0 < B.Z (0, n) ω) (hz1 : ∀ n, 0 < B.Z (1, n) ω)
    (hz2 : ∀ n, 0 < B.Z (2, n) ω)
    (hu : ∀ b : ℝ, ∃ n, b < B.Tup n ω) (hd : ∀ b : ℝ, ∃ n, b < B.Tdown n ω)
    (s : ℝ) (hs : 0 < s) (hXs : B.X P 0 s ω ≤ 0) :
    ∃ n : ℕ, B.X P 0 (B.Tdown n ω) ω ≤ 0 ∧ 0 < B.Tdown n ω ∧ B.Tdown n ω ≤ s := by
  let K : ℕ := B.Ndown s ω
  have hKmem : s < B.Tdown K ω := by
    dsimp [K]
    simpa only [Basis.Ndown] using (affRuin2_cnt_mem hd s)
  have hKpos : 0 < K := by
    by_contra hz
    have hK0 : K = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hz)
    have hNdown0 : B.Ndown 0 ω = 0 := by
      refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
      simpa [Basis.Tdown] using hz1 0
    have hno0 : B.Ndown s ω = B.Ndown 0 ω := by
      dsimp [K] at hK0
      rw [hK0, hNdown0]
    have hflow := X_gt_flow_of_no_claim_wp2 P hS B 0 ω hz2 hu 0 s hs hno0
    have hX0 : B.X P 0 0 ω = 0 := X_zero_eq_wp2 B P ω hz0 hz1
    rw [hX0, zero_mul] at hflow
    linarith
  let m : ℕ := K - 1
  have hm_lt_sInf : m < sInf {n : ℕ | s < B.Tdown n ω} := by
    dsimp [m, K, Basis.Ndown] at hKpos ⊢
    omega
  have hTd_le_s : B.Tdown m ω ≤ s := not_lt.mp (Nat.notMem_of_lt_sInf hm_lt_sInf)
  have hmono : StrictMono (fun n => B.Tdown n ω) := by
    simpa only [Basis.Tdown] using (affRuin2_strictMono B (1 : Fin 4) ω hz1)
  have hTd_pos : 0 < B.Tdown m ω := by
    have h0pos : 0 < B.Tdown 0 ω := by simpa [Basis.Tdown] using hz1 0
    exact lt_of_lt_of_le h0pos (hmono.monotone (Nat.zero_le m))
  have hNdown_at : B.Ndown (B.Tdown m ω) ω = K := by
    calc B.Ndown (B.Tdown m ω) ω = sInf {n : ℕ | B.Tdown m ω < B.Tdown n ω} := rfl
      _ = m + 1 := affRuin2_cnt_at hmono m
      _ = K := by dsimp [m]; omega
  have hno : B.Ndown s ω = B.Ndown (B.Tdown m ω) ω := by
    dsimp [K] at hNdown_at
    exact hNdown_at.symm
  have hXtd_le : B.X P 0 (B.Tdown m ω) ω ≤ 0 := by
    by_cases heq : B.Tdown m ω = s
    · rw [heq]; exact hXs
    · have hlt_m : B.Tdown m ω < s := lt_of_le_of_ne hTd_le_s heq
      have hflow := X_gt_flow_of_no_claim_wp2 P hS B 0 ω hz2 hu (B.Tdown m ω) s hlt_m hno
      have hexppos : 0 < Real.exp (P.r * (s - B.Tdown m ω)) := Real.exp_pos _
      nlinarith
  exact ⟨m, hXtd_le, hTd_pos, hTd_le_s⟩

/-- A.e. countable claim-epoch representation of the ruin time at `x = 0`:
`tau = inf over claim epochs at which X <= 0`. -/
lemma tau_zero_eq_iInf_claim_wp2 (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    ∀ᵐ ω ∂B.P, B.tau P 0 ω =
      ⨅ (n : ℕ) (_ : B.X P 0 (B.Tdown n ω) ω ≤ 0 ∧ 0 < B.Tdown n ω),
        ENNReal.ofReal (B.Tdown n ω) := by
  obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
  have hlp : 0 < P.lamPlus := hS.2.2.1
  have hlm : 0 < P.lamMinus := hS.2.2.2.1
  have hmu : 0 < P.μ := hS.2.2.2.2.1
  filter_upwards [
    affRuin2_pos B hm P.lamPlus hlp 0 h0,
    affRuin2_pos B hm P.lamMinus hlm 1 h1,
    affRuin2_pos B hm P.μ hmu 2 h2,
    affRuin2_tendsto B hprob hm hind P.lamPlus hlp 0 h0,
    affRuin2_tendsto B hprob hm hind P.lamMinus hlm 1 h1] with ω hz0 hz1 hz2 hu hd
  apply le_antisymm
  · refine le_iInf (fun n => ?_)
    refine le_iInf (fun hn : B.X P 0 (B.Tdown n ω) ω ≤ 0 ∧ 0 < B.Tdown n ω => ?_)
    exact (iInf_le (fun s => ⨅ (_ : 0 < s ∧ B.X P 0 s ω ≤ 0), ENNReal.ofReal s) (B.Tdown n ω)).trans
      (iInf_le (fun _ : (0 < B.Tdown n ω ∧ B.X P 0 (B.Tdown n ω) ω ≤ 0) =>
        ENNReal.ofReal (B.Tdown n ω)) ⟨hn.2, hn.1⟩)
  · rw [Basis.tau]
    refine le_iInf (fun s => ?_)
    refine le_iInf (fun hs : 0 < s ∧ B.X P 0 s ω ≤ 0 => ?_)
    obtain ⟨n, hXn, hTnpos, hTnle⟩ :=
      claim_attainment_wp2 P hS B ω hz0 hz1 hz2 hu hd s hs.1 hs.2
    exact (iInf_le (fun n => ⨅ (_ : B.X P 0 (B.Tdown n ω) ω ≤ 0 ∧ 0 < B.Tdown n ω),
      ENNReal.ofReal (B.Tdown n ω)) n).trans
      ((iInf_le (fun _ : (B.X P 0 (B.Tdown n ω) ω ≤ 0 ∧ 0 < B.Tdown n ω) =>
        ENNReal.ofReal (B.Tdown n ω)) ⟨hXn, hTnpos⟩).trans
        (ENNReal.ofReal_le_ofReal hTnle))


end AffineStorage.Ruin


/- ===== inlined: WP5_meas.lean ===== -/


set_option maxHeartbeats 400000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Part D: measurability consequences -/

/-- H2 (a.e. strong form): `tau P 0` is a.e.-strongly-measurable under `B.P`. -/
lemma tau_zero_aestronglyMeasurable_wp2 (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    AEStronglyMeasurable (B.tau P 0) B.P := by
  obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
  have hBvalid : B.IsValid P := ⟨hprob, hm, hind, h0, h1, h2, h3⟩
  let pred : ℕ → Ω → Prop := fun n ω => B.X P 0 (B.Tdown n ω) ω ≤ 0 ∧ 0 < B.Tdown n ω
  let gclaim : Ω → ℝ≥0∞ := fun ω =>
    ⨅ (n : ℕ) (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)
  have hpredset : ∀ n, MeasurableSet {ω | pred n ω} := by
    intro n
    have hf : Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2) := X_joint_measurable_zero_wp2 P B hBvalid
    have ht : Measurable (B.Tdown n) := measurable_Tdown B hm n
    have hphi : Measurable (fun ω : Ω => (B.Tdown n ω, ω)) := ht.prodMk measurable_id
    have hXat : Measurable (fun ω => B.X P 0 (B.Tdown n ω) ω) := by
      intro U hU
      change MeasurableSet ((fun ω : Ω => (B.Tdown n ω, ω)) ⁻¹' {p : ℝ × Ω | B.X P 0 p.1 p.2 ∈ U})
      exact (hf hU).preimage hphi
    exact (measurableSet_le hXat measurable_const).inter
      (measurableSet_lt measurable_const (measurable_Tdown B hm n))
  have hofreal : ∀ n, Measurable (fun ω => ENNReal.ofReal (B.Tdown n ω)) :=
    fun n => ENNReal.measurable_ofReal.comp (measurable_Tdown B hm n)
  have hinner : ∀ n, Measurable (fun ω => ⨅ (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)) := by
    intro n
    have heq : (fun ω => ⨅ (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)) =
        fun ω => if pred n ω then ENNReal.ofReal (B.Tdown n ω) else ⊤ := by
      funext ω
      rw [ciInf_eq_ite]
      simp
    rw [heq]
    exact Measurable.ite (hpredset n) (hofreal n) measurable_const
  have hgclaim : Measurable gclaim :=
    Measurable.iInf (fun n => hinner n)
  have hae : (fun ω => B.tau P 0 ω) =ᵐ[B.P] gclaim := by
    filter_upwards [tau_zero_eq_iInf_claim_wp2 P hS B hBvalid] with ω hω
    exact hω
  exact (hgclaim.aestronglyMeasurable).congr hae.symm

/-- A.e. measurability of the ruin-time ray: measurable set agreeing with
`{tau < ofReal s}` off a `B.P`-null set. -/
lemma measurableSet_tau_Iio_mod_null_wp2 (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) (s : ℝ) :
    ∃ Sset : Set Ω, MeasurableSet Sset ∧
      {ω | B.tau P 0 ω < ENNReal.ofReal s} =ᵐ[B.P] Sset := by
  obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
  have hBvalid : B.IsValid P := ⟨hprob, hm, hind, h0, h1, h2, h3⟩
  let pred : ℕ → Ω → Prop := fun n ω => B.X P 0 (B.Tdown n ω) ω ≤ 0 ∧ 0 < B.Tdown n ω
  let gclaim : Ω → ℝ≥0∞ := fun ω =>
    ⨅ (n : ℕ) (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)
  have hpredset : ∀ n, MeasurableSet {ω | pred n ω} := by
    intro n
    have hf : Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2) := X_joint_measurable_zero_wp2 P B hBvalid
    have ht : Measurable (B.Tdown n) := measurable_Tdown B hm n
    have hphi : Measurable (fun ω : Ω => (B.Tdown n ω, ω)) := ht.prodMk measurable_id
    have hXat : Measurable (fun ω => B.X P 0 (B.Tdown n ω) ω) := by
      intro U hU
      change MeasurableSet ((fun ω : Ω => (B.Tdown n ω, ω)) ⁻¹' {p : ℝ × Ω | B.X P 0 p.1 p.2 ∈ U})
      exact (hf hU).preimage hphi
    exact (measurableSet_le hXat measurable_const).inter
      (measurableSet_lt measurable_const (measurable_Tdown B hm n))
  have hinner : ∀ n, Measurable (fun ω => ⨅ (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)) := by
    intro n
    have heq : (fun ω => ⨅ (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)) =
        fun ω => if pred n ω then ENNReal.ofReal (B.Tdown n ω) else ⊤ := by
      funext ω
      rw [ciInf_eq_ite]
      simp
    rw [heq]
    exact Measurable.ite (hpredset n)
      (ENNReal.measurable_ofReal.comp (measurable_Tdown B hm n)) measurable_const
  have hgclaim : Measurable gclaim := Measurable.iInf (fun n => hinner n)
  refine ⟨{ω | gclaim ω < ENNReal.ofReal s}, ?_, ?_⟩
  · exact measurableSet_lt hgclaim measurable_const
  · filter_upwards [tau_zero_eq_iInf_claim_wp2 P hS B hBvalid] with ω hω
    change (B.tau P 0 ω < ENNReal.ofReal s) = (gclaim ω < ENNReal.ofReal s)
    rw [hω]


end AffineStorage.Ruin


/- ===== inlined: R4_comparison.lean ===== -/


set_option maxHeartbeats 600000

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

variable {Ω : Type*} [MeasurableSpace Ω]

/-! WP-6 (wave2/wp0_fresh/wp6): R4 completion from the a.e. measurability assets.
The comparison layer is the GAP_MEMO §3 skeleton with the literal Borel `htau`
replaced by `hASTMMtau` plus the mod-null ray set of `WP5_meas`. -/

/-- A measurable surrogate `g` for `tau P 0` (a.e. equal), plus AEStronglyMeasurable
of the penalty at capital 0, obtained from joint measurability of `X`/`Xminus`. -/
lemma tau_payoff_surrogate_wp6 (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P)
    (hjointX : Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2))
    (hjointXminus : Measurable (fun p : ℝ × Ω => B.Xminus P 0 p.1 p.2)) :
    ∃ g : Ω → ℝ≥0∞, Measurable g ∧ (fun ω => B.tau P 0 ω) =ᵐ[B.P] g ∧
      AEStronglyMeasurable (B.payoff P 0) B.P := by
  obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
  have hBvalid : B.IsValid P := ⟨hprob, hm, hind, h0, h1, h2, h3⟩
  let pred : ℕ → Ω → Prop := fun n ω => B.X P 0 (B.Tdown n ω) ω ≤ 0 ∧ 0 < B.Tdown n ω
  let g : Ω → ℝ≥0∞ := fun ω => ⨅ (n : ℕ) (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)
  have hpredset : ∀ n, MeasurableSet {ω | pred n ω} := by
    intro n
    have hf : Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2) := hjointX
    have ht : Measurable (B.Tdown n) := measurable_Tdown B hm n
    have hphi : Measurable (fun ω : Ω => (B.Tdown n ω, ω)) := ht.prodMk measurable_id
    have hXat : Measurable (fun ω => B.X P 0 (B.Tdown n ω) ω) := by
      intro U hU
      change MeasurableSet ((fun ω : Ω => (B.Tdown n ω, ω)) ⁻¹' {p : ℝ × Ω | B.X P 0 p.1 p.2 ∈ U})
      exact (hf hU).preimage hphi
    exact (measurableSet_le hXat measurable_const).inter
      (measurableSet_lt measurable_const ht)
  have hinner : ∀ n, Measurable (fun ω => ⨅ (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)) := by
    intro n
    have heq : (fun ω => ⨅ (_ : pred n ω), ENNReal.ofReal (B.Tdown n ω)) =
        fun ω => if pred n ω then ENNReal.ofReal (B.Tdown n ω) else ⊤ := by
      funext ω
      rw [ciInf_eq_ite]
      simp
    rw [heq]
    exact Measurable.ite (hpredset n) (ENNReal.measurable_ofReal.comp (measurable_Tdown B hm n))
      measurable_const
  have hg : Measurable g := Measurable.iInf (fun n => hinner n)
  have hg_ae : (fun ω => B.tau P 0 ω) =ᵐ[B.P] g := by
    filter_upwards [tau_zero_eq_iInf_claim_wp2 P hS B hBvalid] with ω hω
    exact hω
  have hgtr : Measurable (fun ω => (g ω).toReal) := ENNReal.measurable_toReal.comp hg
  have hphi2 : Measurable (fun ω : Ω => ((g ω).toReal, ω)) := hgtr.prodMk measurable_id
  have hXg : Measurable (fun ω => B.X P 0 (g ω).toReal ω) := by
    intro U hU
    change MeasurableSet ((fun ω : Ω => ((g ω).toReal, ω)) ⁻¹' {p : ℝ × Ω | B.X P 0 p.1 p.2 ∈ U})
    exact (hjointX hU).preimage hphi2
  have hXmg : Measurable (fun ω => B.Xminus P 0 (g ω).toReal ω) := by
    intro U hU
    change MeasurableSet ((fun ω : Ω => ((g ω).toReal, ω)) ⁻¹' {p : ℝ × Ω | B.Xminus P 0 p.1 p.2 ∈ U})
    exact (hjointXminus hU).preimage hphi2
  let pay_surr : Ω → ℝ := fun ω =>
    Real.exp (-(P.α * (g ω).toReal) + P.β * B.X P 0 (g ω).toReal ω
      - P.γ * B.Xminus P 0 (g ω).toReal ω)
  have hpay_surr : Measurable pay_surr := by
    dsimp [pay_surr]
    fun_prop
  have hpay_ae : (fun ω => B.payoff P 0 ω) =ᵐ[B.P] pay_surr := by
    filter_upwards [hg_ae] with ω hω
    dsimp [pay_surr]
    rw [Basis.payoff, hω]
  exact ⟨g, hg, hg_ae, (hpay_surr.aestronglyMeasurable).congr hpay_ae.symm⟩

/-- The horizon slice integrand is a.e.-strongly-measurable: the ray equals a measurable
set a.e. and the penalty is a.e.-equal to a measurable surrogate. -/
lemma ray_integrand_aestronglyMeasurable_wp6 (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P)
    (hjointX : Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2))
    (hjointXminus : Measurable (fun p : ℝ × Ω => B.Xminus P 0 p.1 p.2))
    (s : ℝ) :
    AEStronglyMeasurable (Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0)) B.P := by
  classical
  obtain ⟨hprob, hm, hind, h0, h1, h2, h3⟩ := hB
  have hBvalid : B.IsValid P := ⟨hprob, hm, hind, h0, h1, h2, h3⟩
  obtain ⟨g, hg, hg_ae, hpayASTMM⟩ :=
    tau_payoff_surrogate_wp6 P hS B hBvalid hjointX hjointXminus
  obtain ⟨Sset, hSset, hSae⟩ := measurableSet_tau_Iio_mod_null_wp2 P hS B hBvalid s
  -- rebuild the measurable payoff surrogate from g (same expression as in the lemma above)
  have hgtr : Measurable (fun ω => (g ω).toReal) := ENNReal.measurable_toReal.comp hg
  have hphi2 : Measurable (fun ω : Ω => ((g ω).toReal, ω)) := hgtr.prodMk measurable_id
  have hXg : Measurable (fun ω => B.X P 0 (g ω).toReal ω) := by
    intro U hU
    change MeasurableSet ((fun ω : Ω => ((g ω).toReal, ω)) ⁻¹' {p : ℝ × Ω | B.X P 0 p.1 p.2 ∈ U})
    exact (hjointX hU).preimage hphi2
  have hXmg : Measurable (fun ω => B.Xminus P 0 (g ω).toReal ω) := by
    intro U hU
    change MeasurableSet ((fun ω : Ω => ((g ω).toReal, ω)) ⁻¹' {p : ℝ × Ω | B.Xminus P 0 p.1 p.2 ∈ U})
    exact (hjointXminus hU).preimage hphi2
  let pay_surr : Ω → ℝ := fun ω =>
    Real.exp (-(P.α * (g ω).toReal) + P.β * B.X P 0 (g ω).toReal ω
      - P.γ * B.Xminus P 0 (g ω).toReal ω)
  have hpay_surr : Measurable pay_surr := by
    dsimp [pay_surr]
    fun_prop
  have hpay_ae : (fun ω => B.payoff P 0 ω) =ᵐ[B.P] pay_surr := by
    filter_upwards [hg_ae] with ω hω
    dsimp [pay_surr]
    rw [Basis.payoff, hω]
  have hAE : (fun ω => Sset.indicator pay_surr ω) =ᵐ[B.P]
      (fun ω => Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) ω) := by
    filter_upwards [hSae, hpay_ae] with ω hset hpay
    by_cases hmemS : ω ∈ Sset
    · have hmemR : ω ∈ {ω | B.tau P 0 ω < ENNReal.ofReal s} := Eq.mpr hset hmemS
      simp [hmemS, hmemR, hpay]
    · have hmemR : ω ∉ {ω | B.tau P 0 ω < ENNReal.ofReal s} := by
        intro h
        exact hmemS (Eq.mp hset h)
      simp [hmemS, hmemR]
  exact ((hpay_surr.indicator hSset).aestronglyMeasurable).congr hAE

/-- Integrability of the slice integrand: `0 ≤ f_s ≤ 1` a.e. on a probability space. -/
lemma integrable_ray_integrand_wp6 (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P)
    (hjointX : Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2))
    (hjointXminus : Measurable (fun p : ℝ × Ω => B.Xminus P 0 p.1 p.2))
    (s : ℝ) :
    Integrable (Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0)) B.P := by
  haveI : IsProbabilityMeasure B.P := hB.1
  exact MeasureTheory.Integrable.of_bound
    (ray_integrand_aestronglyMeasurable_wp6 P hS B hB hjointX hjointXminus s) 1 (by
      filter_upwards [ae_payoff_le_one P hS B hB (le_refl 0)] with ω hω
      rw [Set.indicator_apply]
      split_ifs with h
      · have hpos : 0 ≤ B.payoff P 0 ω := (Real.exp_pos _).le
        have hle := hω (lt_trans h ENNReal.ofReal_lt_top)
        rwa [Real.norm_eq_abs, abs_of_nonneg hpos]
      · simp)

/-- The outer integrand `G(s) = ∫ω f_s` is monotone in `s`. -/
lemma rho_inner_monotone_wp6 (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P)
    (hjointX : Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2))
    (hjointXminus : Measurable (fun p : ℝ × Ω => B.Xminus P 0 p.1 p.2)) :
    Monotone (fun s => ∫ ω, Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s}
      (B.payoff P 0) ω ∂B.P) := by
  intro s1 s2 hle
  haveI : IsProbabilityMeasure B.P := hB.1
  refine integral_mono_ae
    (integrable_ray_integrand_wp6 P hS B hB hjointX hjointXminus s1)
    (integrable_ray_integrand_wp6 P hS B hB hjointX hjointXminus s2) ?_
  filter_upwards [] with ω
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    exact h2 (lt_of_lt_of_le h1 (ENNReal.ofReal_le_ofReal hle))
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- R4 completed from H1 + a.e.-strong measurability of `tau P 0`. -/
lemma rho_zero_pos_of_aestronglyMeasurable_proof (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P)
    (hjointX : Measurable (fun p : ℝ × Ω => B.X P 0 p.1 p.2))
    (hjointXminus : Measurable (fun p : ℝ × Ω => B.Xminus P 0 p.1 p.2))
    (hASTMMtau : AEStronglyMeasurable (B.tau P 0) B.P) :
    0 < rho B P 0 := by
  classical
  haveI : IsProbabilityMeasure B.P := hB.1
  obtain ⟨ε, hε, hA⟩ := killEvent_pos P hS B hB
  let s_ : ℝ := u0 P ε + 1
  have hs_pos : 0 < s_ := by dsimp [s_]; linarith [u0_pos P hS hε]
  let G : ℝ → ℝ := fun s => ∫ ω,
    Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) ω ∂B.P
  have hGmono : Monotone G := rho_inner_monotone_wp6 P hS B hB hjointX hjointXminus
  have hGmeas : Measurable G := hGmono.measurable
  have hν : 0 < P.ν := hS.2.2.2.2.2.1
  haveI : IsProbabilityMeasure (expMeasure P.ν) := isProbabilityMeasure_expMeasure hν
  have hGnonneg : ∀ s, 0 ≤ G s := by
    intro s
    dsimp [G]
    exact integral_nonneg (fun ω => by
      rw [Set.indicator_apply]
      split_ifs with h
      · exact (Real.exp_pos _).le
      · exact le_rfl)
  have hGle : ∀ s, G s ≤ 1 := by
    intro s
    have hint : Integrable (fun _ : Ω => (1 : ℝ)) B.P := integrable_const 1
    have hfint := integrable_ray_integrand_wp6 P hS B hB hjointX hjointXminus s
    calc G s = ∫ ω, Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) ω ∂B.P := rfl
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂B.P := integral_mono_ae hfint hint (by
        filter_upwards [ae_payoff_le_one P hS B hB (le_refl 0)] with ω hpay
        rw [Set.indicator_apply]
        split_ifs with h
        · exact hpay (lt_trans h ENNReal.ofReal_lt_top)
        · norm_num)
      _ = 1 := by simp
  have hGae : AEStronglyMeasurable G (expMeasure P.ν) := hGmeas.aestronglyMeasurable
  have hGint : Integrable G (expMeasure P.ν) := by
    exact MeasureTheory.Integrable.of_bound hGae 1 (by
      filter_upwards [] with s
      rw [Real.norm_eq_abs, abs_of_nonneg (hGnonneg s)]
      exact hGle s)
  have hGpos : ∀ s ∈ Set.Ici s_, 0 < G s := by
    intro s hs
    have hfint := integrable_ray_integrand_wp6 P hS B hB hjointX hjointXminus s
    have hnonneg : 0 ≤ᵐ[B.P] (fun ω => Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s}
        (B.payoff P 0) ω) := Eventually.of_forall (fun ω => by
      change (0 : ℝ) ≤ Set.indicator {ω | B.tau P 0 ω < ENNReal.ofReal s} (B.payoff P 0) ω
      rw [Set.indicator_apply]
      split_ifs with h
      · exact (Real.exp_pos _).le
      · exact le_rfl)
    dsimp [G]
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hfint]
    refine lt_of_lt_of_le hA (measure_mono ?_)
    intro ω hωkill
    rw [Function.mem_support]
    rw [Set.indicator_apply]
    have hτ : B.tau P 0 ω = ENNReal.ofReal (B.Z (1, 0) ω) := tau_z10 P hS B hB ε hωkill
    have hz : B.Z (1, 0) ω ≤ u0 P ε := z10_le_u0 P hS B hB ε hωkill
    have hlt_s0s : ENNReal.ofReal s_ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hs
    have hlt_u0 : ENNReal.ofReal (u0 P ε) < ENNReal.ofReal s_ :=
      (ENNReal.ofReal_lt_ofReal_iff hs_pos).2 (by dsimp [s_]; linarith)
    have hray : B.tau P 0 ω < ENNReal.ofReal s := by
      rw [hτ]
      exact lt_of_lt_of_le (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hz) hlt_u0) hlt_s0s
    rw [if_pos (show ω ∈ {ω | B.tau P 0 ω < ENNReal.ofReal s} from hray)]
    exact ne_of_gt (Real.exp_pos _)
  have hIci_pos : 0 < expMeasure P.ν (Set.Ici s_) := by
    have hIoi := expMeasure_Ioi_pos P.ν hν (le_of_lt hs_pos)
    exact lt_of_lt_of_le hIoi (measure_mono (by intro x hx; exact le_of_lt (show s_ < x from hx)))
  rw [rho]
  change 0 < ∫ s, G s ∂(expMeasure P.ν)
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall hGnonneg) hGint]
  exact lt_of_lt_of_le hIci_pos (measure_mono (by
    intro s hsIci
    rw [Function.mem_support]
    exact ne_of_gt (hGpos s hsIci)))

end AffineStorage.Ruin


/- ===== final assembly ===== -/
namespace AffineStorage.Ruin

/-- R4 from the standing assumptions alone: H1 and the a.e. measurability of τ_ are
derived from the validity of the basis, then fed to the a.e. comparison layer. -/
lemma rho_zero_pos_proof (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) : 0 < rho B P 0 := by
  exact rho_zero_pos_of_aestronglyMeasurable_proof P hS B hB
    (X_joint_measurable_zero_wp2 P B hB)
    (Xminus_joint_measurable_zero_wp2 P B hB)
    (tau_zero_aestronglyMeasurable_wp2 P hS B hB)

end AffineStorage.Ruin

theorem solution (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    0 < rho B P 0 :=
  @AffineStorage.Ruin.rho_zero_pos_proof P hS Ω _ B hB
