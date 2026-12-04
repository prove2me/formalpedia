-- Prove2me | solution 1 for TemporalVoter.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T10:52:20.962616+00:00
-- url     : https://prove2.me/submissions/323f7c4b-7985-4e04-8836-74b8f1944ec5

import Theorems.hex_ce.hex_89.Thm_TemporalVoter_lemma_2_8
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals

open MeasureTheory ProbabilityTheory TemporalVoter Finset Preorder
open scoped Classical

noncomputable section

set_option maxHeartbeats 1000000

namespace TemporalVoter

variable {V : Type} [Fintype V]

private def candidates (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) : Set ℕ :=
  {t | stoppingTimes T Δ j ω ≤ t ∧
    (T.vol (minoritySet T (ω t)) ∉
      Set.Icc (T.vol (minoritySet T (ω (stoppingTimes T Δ j ω))) / 2)
        (3 * T.vol (minoritySet T (ω (stoppingTimes T Δ j ω))) / 2) ∨
      minoritySet T (ω t) = ∅)} ∪ {Iplus Δ j + 1}

private theorem stop_mem (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) :
    stoppingTimes T Δ (j + 1) ω ∈ candidates T Δ j ω :=
  Nat.sInf_mem ⟨Iplus Δ j + 1, Or.inr rfl⟩

private theorem stop_le_of_mem (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ)
    (ω : ℕ → V → Fin 2) {n : ℕ} (hn : n ∈ candidates T Δ j ω) :
    stoppingTimes T Δ (j + 1) ω ≤ n := Nat.sInf_le hn

private theorem stop_cap (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) :
    stoppingTimes T Δ (j + 1) ω ≤ Iplus Δ j + 1 :=
  stop_le_of_mem T Δ j ω (Or.inr rfl)

private theorem stop_mono_succ (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ)
    (ω : ℕ → V → Fin 2) : stoppingTimes T Δ j ω ≤ stoppingTimes T Δ (j + 1) ω := by
  rcases stop_mem T Δ j ω with h | h
  · exact h.1
  · change stoppingTimes T Δ (j + 1) ω = Iplus Δ j + 1 at h
    rw [h]
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      refine (stop_cap T Δ j ω).trans ?_
      unfold Iplus Iminus
      rw [Finset.sum_range_succ (f := Δ)]
      omega

private theorem stop_prefix (T : TemporalGraph V) (Δ : ℕ → ℕ) (j c : ℕ)
    (ω η : ℕ → V → Fin 2) (hagree : ∀ i ≤ c, ω i = η i)
    (hω : stoppingTimes T Δ j ω ≤ c) : stoppingTimes T Δ j ω = stoppingTimes T Δ j η := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hb := (stop_mono_succ T Δ j ω).trans hω
    have he := ih hb
    have hmem (i : ℕ) (hi : i ≤ c) : i ∈ candidates T Δ j ω ↔ i ∈ candidates T Δ j η := by
      simp only [candidates, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        hagree i hi, hagree (stoppingTimes T Δ j ω) hb, ← he]
    have h₁ := stop_le_of_mem T Δ j η ((hmem _ hω).1 (stop_mem T Δ j ω))
    have h₂ := stop_le_of_mem T Δ j ω ((hmem _ (h₁.trans hω)).2 (stop_mem T Δ j η))
    exact le_antisymm h₂ h₁

private theorem measurable_prefix_event {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (c : ℕ) (E : Set (ℕ → α))
    (hE : ∀ ω η, (∀ i ≤ c, ω i = η i) → (ω ∈ E ↔ η ∈ E)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => α) c] E := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨(frestrictLe c) '' E, MeasurableSet.of_discrete, ?_⟩
  ext ω
  change (∃ η ∈ E, frestrictLe c η = frestrictLe c ω) ↔ ω ∈ E
  constructor
  · rintro ⟨η, hη, he⟩
    apply (hE η ω ?_).1 hη
    intro i hi
    exact congrFun he (⟨i, Finset.mem_Iic.2 hi⟩ : ↥(Finset.Iic c))
  · intro hω
    exact ⟨ω, hω, rfl⟩

private theorem stop_isStoppingTime (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => V → Fin 2))
      (fun ω => (stoppingTimes T Δ j ω : WithTop ℕ)) := by
  intro c
  apply measurable_prefix_event
  intro ω η hagree
  change (↑(stoppingTimes T Δ j ω) : WithTop ℕ) ≤ ↑c ↔
    (↑(stoppingTimes T Δ j η) : WithTop ℕ) ≤ ↑c
  have hcoe (n m : ℕ) : (n : WithTop ℕ) ≤ (m : WithTop ℕ) ↔ n ≤ m := WithTop.coe_le_coe
  rw [hcoe, hcoe]
  constructor
  · intro hω
    rwa [← stop_prefix T Δ j c ω η hagree hω]
  · intro hη
    rwa [← stop_prefix T Δ j c η ω (fun i hi => (hagree i hi).symm) hη]

private theorem stoppedHistory_measurable (T : TemporalGraph V) (Δ : ℕ → ℕ) (j tj : ℕ)
    (h : ℕ → V → Fin 2) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => V → Fin 2) tj]
      (stoppedHistoryEvent T Δ j tj h) := by
  apply measurable_prefix_event
  intro ω η hagree
  constructor
  · rintro ⟨hω, hp⟩
    exact ⟨(stop_prefix T Δ j tj ω η hagree hω.le).symm.trans hω,
      fun i hi => (hagree i hi).symm.trans (hp i hi)⟩
  · rintro ⟨hη, hp⟩
    exact ⟨(stop_prefix T Δ j tj η ω (fun i hi => (hagree i hi).symm) hη.le).symm.trans hη,
      fun i hi => (hagree i hi).trans (hp i hi)⟩

end TemporalVoter

private theorem integrable_eval {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (P : Measure (ℕ → α)) [IsFiniteMeasure P] (t : ℕ) (f : α → ℝ) :
    Integrable (fun ω => f (ω t)) P := by
  have heval : Measurable (fun ω : ℕ → α => ω t) := measurable_pi_apply _
  exact (Integrable.of_finite (μ := P.map _) (f := f)).comp_measurable heval

private theorem telescoping (A : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ t ∈ Finset.Ico a b, (A (t + 1) - A t)) = A b - A a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    simp [ha]
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]
      ring
    · have hh : b + 1 = a := by omega
      change (∑ t ∈ Finset.Ico a (b + 1), (A (t + 1) - A t)) = A (b + 1) - A a
      simp [hh]

private theorem vol_pos_of_ne_empty {V : Type} [Fintype V] (T : TemporalGraph V) (S : Finset V)
    (hS : S ≠ ∅) : 0 < T.vol S := by
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  exact (by exact_mod_cast T.one_le_d v : (0 : ℝ) < T.d v).trans_le
    (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hv)

private theorem minority_vol_le_m {V : Type} [Fintype V] (T : TemporalGraph V) (x : V → Fin 2) :
    T.vol (minoritySet T x) ≤ T.m := by
  have hsum : T.vol (opinionZeroSet x) + T.vol (opinionZeroSet x)ᶜ = 2 * T.m := by
    unfold TemporalGraph.vol TemporalGraph.m
    rw [Finset.sum_add_sum_compl]
    ring
  unfold minoritySet
  split_ifs <;> linarith

private theorem cut_nonneg {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (s : Finset V) :
    0 ≤ T.cut t s := Nat.cast_nonneg _

private theorem good_cut_time {V : Type} [Fintype V] (T : TemporalGraph V) {a b : ℕ} (hab : a ≤ b)
    {p : ℝ} (hp : p ≤ intervalCond T a b) {s : Finset V} (hs : 0 < T.vol s) (hm : T.vol s ≤ T.m) :
    ∃ t ∈ Finset.Icc a b, p * T.vol s ≤ T.cut t s := by
  have hnonempty : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.Icc a b) (fun u => condAt T u s) hnonempty
  have hmin : intervalCond T a b ≤ intervalCondSet T a b s := by
    let f (A : {S : Finset V // 0 < T.vol S ∧ T.vol S ≤ T.m}) := intervalCondSet T a b A.1
    have hf : BddBelow (Set.range f) := ⟨0, Set.forall_mem_range.mpr fun A =>
      Real.iSup_nonneg fun u => div_nonneg (cut_nonneg T u A.1) A.2.1.le⟩
    exact ciInf_le hf ⟨s, hs, hm⟩
  have hupper : intervalCondSet T a b s ≤ condAt T t s :=
    Real.iSup_le (fun u => hmax u u.2) (div_nonneg (cut_nonneg T t s) hs.le)
  exact ⟨t, ht, (le_div_iff₀ hs).mp (hp.trans (hmin.trans hupper))⟩

private theorem sum_active {Ω : Type} (ω : Ω) (τ : Ω → ℕ) (a b : ℕ) (hb : τ ω ≤ b)
    (f : ℕ → Ω → ℝ) :
    (∑ t ∈ Finset.Ico a b, Set.indicator {η | t < τ η} (f t) ω) =
      ∑ t ∈ Finset.Ico a (τ ω), f t ω := by
  have he (t : ℕ) : Set.indicator {η | t < τ η} (f t) ω = if t < τ ω then f t ω else 0 := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [he]
  rw [← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

theorem solution {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) (hΔ : ∀ j, 1 ≤ Δ j) (_hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1)
    (hcond : ∀ j, φ j ≤ intervalCond T (Iminus Δ j) (Iplus Δ j))
    (j tj : ℕ) (h : ℕ → V → Fin 2)
    (hpos : 0 < voterLaw T 2 σ₀ (stoppedHistoryEvent T Δ j tj h))
    (hstable : IsStable T σ₀ Δ j tj h) (hs : minoritySet T (h tj) ≠ ∅) :
    φ j * T.vol (minoritySet T (h tj)) / 8 ≤
      ∫ ω, (∑ t ∈ Finset.Ico tj (stoppingTimes T Δ (j + 1) ω), T.cut t (minoritySet T (ω t)))
        ∂(voterLaw T 2 σ₀)[|stoppedHistoryEvent T Δ j tj h] := by
  let P := voterLaw T 2 σ₀
  let E := stoppedHistoryEvent T Δ j tj h
  let ν := P[|E]
  let τ := stoppingTimes T Δ (j + 1)
  let M := Iplus Δ j + 1
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin 2)
  let S := minoritySet T (h tj)
  let v := T.vol S
  let X (t : ℕ) (ω : ℕ → V → Fin 2) := T.vol (minoritySet T (ω t))
  let cut (u t : ℕ) (ω : ℕ → V → Fin 2) := T.cut u (minoritySet T (ω t))
  let D (ω : ℕ → V → Fin 2) := |X (τ ω) ω - v|
  have : IsProbabilityMeasure P := by unfold P voterLaw; infer_instance
  change 0 < P E at hpos
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos.ne'
  have hE : MeasurableSet[F tj] E := stoppedHistory_measurable T Δ j tj h
  have hE₀ := F.le tj E hE
  have hνE : ∀ᵐ ω ∂ν, ω ∈ E := Measure.ae_smul_measure (ae_restrict_mem (μ := P) hE₀) (P E)⁻¹
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℕ)) := stop_isStoppingTime T Δ (j + 1)
  have hτlo (ω : ℕ → V → Fin 2) (hω : ω ∈ E) : tj ≤ τ ω := hω.1 ▸ stop_mono_succ T Δ j ω
  have hτhi (ω : ℕ → V → Fin 2) : τ ω ≤ M := stop_cap T Δ j ω
  have hv : 0 < v := vol_pos_of_ne_empty T S hs
  have htj : tj ≤ Iminus Δ j := by
    have hne : E.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty] at hpos
      exact (lt_irrefl _ hpos)
    obtain ⟨ω, hω⟩ := hne
    have ht : stoppingTimes T Δ j ω = tj := hω.1
    cases j with
    | zero =>
      change 0 = tj at ht
      simp [← ht]
    | succ j =>
      refine ht ▸ (stop_cap T Δ j ω).trans ?_
      unfold Iplus Iminus
      rw [Finset.sum_range_succ (f := Δ)]
      have := hΔ j
      omega
  obtain ⟨g, hg, hgcut⟩ := good_cut_time T (by unfold Iplus; have := hΔ j; omega : Iminus Δ j ≤ Iplus Δ j)
    (hcond j) hv (minority_vol_le_m T _)
  obtain ⟨hglo, hghi⟩ := Finset.mem_Icc.mp hg
  have hjg : tj ≤ g := htj.trans hglo
  have hgM : g ≤ M := hghi.trans (Nat.le_succ _)
  let b := T.cut g S
  have hb : 0 ≤ b := cut_nonneg T g S
  let C (t : ℕ) (ω : ℕ → V → Fin 2) := cut t t ω
  let R (t : ℕ) (ω : ℕ → V → Fin 2) := |cut g (t + 1) ω - cut g t ω|
  let A (t : ℕ) : Set (ℕ → V → Fin 2) := {ω | t < τ ω}
  let U (ω : ℕ → V → Fin 2) := ∑ t ∈ Finset.Ico tj M, (A t).indicator (C t) ω
  let L (ω : ℕ → V → Fin 2) := ∑ t ∈ Finset.Ico tj g, (A t).indicator (R t) ω
  have hA (t) : MeasurableSet[F t] (A t) := by
    have he : {ω | (t : WithTop ℕ) < (τ ω : WithTop ℕ)} = A t := by
      ext ω
      exact WithTop.coe_lt_coe
    rw [← he]
    exact hτ.measurableSet_gt t
  have hA₀ (t) := F.le t (A t) (hA t)
  have hC (Q : Measure (ℕ → V → Fin 2)) [IsFiniteMeasure Q] (t u : ℕ) : Integrable (cut t u) Q :=
    integrable_eval Q u (fun y => T.cut t (minoritySet T y))
  have hR (Q : Measure (ℕ → V → Fin 2)) [IsFiniteMeasure Q] (t : ℕ) : Integrable (R t) Q :=
    ((hC Q g (t + 1)).sub (hC Q g t)).abs
  have hU (ω) : U ω = ∑ t ∈ Finset.Ico tj (τ ω), C t ω := sum_active ω τ tj M (hτhi ω) C
  have hU_int : Integrable U ν :=
    integrable_finsetSum _ fun t _ => (hC ν t t).indicator (hA₀ t)
  have hL_int : Integrable L ν := integrable_finsetSum _ fun t _ => (hR ν t).indicator (hA₀ t)
  have hD_int : Integrable D ν := by
    have hInt (i : ℕ) : Integrable (fun ω => |X i ω - v|) ν :=
      ((integrable_eval ν i (fun y => T.vol (minoritySet T y))).sub (integrable_const v)).abs
    let Aeq (i : ℕ) : Set (ℕ → V → Fin 2) := {ω | τ ω = i}
    have heq (i) : MeasurableSet (Aeq i) := by
      apply F.le i
      have he : {ω | (τ ω : WithTop ℕ) = (i : WithTop ℕ)} = Aeq i := by
        ext ω
        exact WithTop.coe_inj
      rw [← he]
      exact hτ.measurableSet_eq i
    refine (integrable_finsetSum (Finset.range (M + 1))
      (fun i _ => (hInt i).indicator (heq i))).congr (ae_of_all _ fun ω => ?_)
    simp only [Aeq, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (τ ω)]
    · simp [D]
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun hn => False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (hτhi ω))))
  have hstep (t) (ht : tj ≤ t) : (∫ ω in A t, R t ω ∂ν) ≤ ∫ ω in A t, C t ω ∂ν := by
    let A' := A t ∩ E
    have hA' : MeasurableSet[F t] A' := (hA t).inter (F.mono ht E hE)
    have hc := lemma_2_8 T σ₀ g t
    change P[R t | F t] ≤ᵐ[P] C t at hc
    have hd : (∫ ω in A', R t ω ∂P) ≤ ∫ ω in A', C t ω ∂P := by
      rw [← setIntegral_condExp (F.le t) (hR P t) hA']
      exact integral_mono_ae integrable_condExp.integrableOn (hC P t t).integrableOn (ae_restrict_of_ae hc)
    simp only [ν, ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
    rw [Measure.restrict_restrict (hA₀ t)]
    exact mul_le_mul_of_nonneg_left hd ENNReal.toReal_nonneg
  have hLU : (∫ ω, L ω ∂ν) ≤ ∫ ω, U ω ∂ν := by
    have hI (t : ℕ) (f : (ℕ → V → Fin 2) → ℝ) :
        (∫ ω, (A t).indicator f ω ∂ν) = ∫ ω in A t, f ω ∂ν := integral_indicator (hA₀ t)
    simp only [L, U]
    rw [integral_finsetSum _ (fun t _ => (hR ν t).indicator (hA₀ t)),
      integral_finsetSum _ (fun t _ => (hC ν t t).indicator (hA₀ t))]
    simp_rw [hI]
    refine (Finset.sum_le_sum (fun t ht => hstep t (Finset.mem_Ico.mp ht).1)).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2.trans_le hgM⟩
    · intro t _ _
      exact integral_nonneg fun ω => cut_nonneg T t _
  have hcore (ω : ℕ → V → Fin 2) (hω : ω ∈ E) :
      b ≤ U ω + L ω + (2 * b / v) * D ω := by
    have hU₀ : 0 ≤ U ω := by rw [hU]; exact Finset.sum_nonneg fun t _ => cut_nonneg T t _
    have hL₀ : 0 ≤ L ω := Finset.sum_nonneg fun t _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hD₀ : 0 ≤ (2 * b / v) * D ω := by dsimp only [D]; positivity
    by_cases hsurvive : g < τ ω
    · have hLg : L ω = ∑ t ∈ Finset.Ico tj g, R t ω := by
        refine Finset.sum_congr rfl fun t ht => ?_
        exact Set.indicator_of_mem (show ω ∈ A t from (Finset.mem_Ico.mp ht).2.trans hsurvive) _
      have hW : cut g tj ω = b := congrArg (fun y => T.cut g (minoritySet T y)) (hω.2 tj le_rfl)
      have hdiff : |cut g g ω - b| ≤ L ω := by
        rw [← hW, ← telescoping (fun t => cut g t ω) tj g hjg, hLg]
        exact Finset.abs_sum_le_sum_abs _ _
      have hcut : cut g g ω ≤ U ω := by
        rw [hU]
        exact Finset.single_le_sum (f := fun t => C t ω) (fun t _ => cut_nonneg T t _)
          (Finset.mem_Ico.mpr ⟨hjg, hsurvive⟩)
      have hs := neg_abs_le (cut g g ω - b)
      linarith
    · have hτg : τ ω ≤ g := le_of_not_gt hsurvive
      have hm := stop_mem T Δ j ω
      have hx : X (stoppingTimes T Δ j ω) ω = v := by
        rw [hω.1]
        exact congrArg (fun y => T.vol (minoritySet T y)) (hω.2 tj le_rfl)
      have hdev : v / 2 ≤ D ω := by
        rcases hm with he | he
        · rcases he.2 with he | he
          · change X (τ ω) ω ∉ Set.Icc (X (stoppingTimes T Δ j ω) ω / 2)
              (3 * X (stoppingTimes T Δ j ω) ω / 2) at he
            rw [hx] at he
            by_contra! hbad
            apply he
            have := abs_lt.mp hbad
            exact ⟨by linarith [this.1], by linarith [this.2]⟩
          · have hz : X (τ ω) ω = 0 := by
              dsimp only [X]; rw [show minoritySet T (ω (τ ω)) = ∅ from he]; simp [TemporalGraph.vol]
            simp only [D, hz, zero_sub, abs_neg, abs_of_pos hv]
            linarith
        · change τ ω = M at he
          omega
      have hm := mul_le_mul_of_nonneg_left hdev (by positivity : 0 ≤ 2 * b / v)
      have he : 2 * b / v * (v / 2) = b := by field_simp
      rw [he] at hm
      linarith
  have hstable' : (∫ ω, D ω ∂ν) < v / 8 := hstable
  have htotal := integral_mono_ae (integrable_const b)
    ((hU_int.add hL_int).add (hD_int.const_mul (2 * b / v))) (hνE.mono hcore)
  change (∫ _ω : ℕ → V → Fin 2, b ∂ν) ≤ ∫ ω, (U ω + L ω + 2 * b / v * D ω) ∂ν at htotal
  have hUL : Integrable (fun ω => U ω + L ω) ν := hU_int.add hL_int
  rw [integral_const, probReal_univ, one_smul,
    integral_add hUL (hD_int.const_mul (2 * b / v)), integral_add hU_int hL_int,
    integral_const_mul] at htotal
  have hlast := mul_le_mul_of_nonneg_left hstable'.le (by positivity : 0 ≤ 2 * b / v)
  have he : 2 * b / v * (v / 8) = b / 4 := by
    field_simp
    ring
  rw [he] at hlast
  change φ j * v / 8 ≤ ∫ ω, (∑ t ∈ Finset.Ico tj (τ ω), C t ω) ∂ν
  simp_rw [← hU]
  change φ j * v ≤ b at hgcut
  linarith
