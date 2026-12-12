-- Prove2me | solution 1 for PrivLearn.SQSim.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:46:11.154031+00:00
-- url     : https://prove2.me/submissions/244eed35-2e8c-462a-9120-e87918a50898

import Mathlib
import Definitions.hex_8b.hex_01.Def_PrivLearn_SQSim_Privacy
import Definitions.hex_43.hex_04.Def_PrivLearn_SQSim_LocalAlg
import Definitions.hex_12.hex_7b.Def_PrivLearn_SQSim_SQAlg
import Definitions.hex_74.hex_d6.Def_PrivLearn_SQSim_Estimate

open PrivLearn.SQSim
open MeasureTheory


/-!
# Adaptive local-to-SQ simulation

The state machine, its finite-horizon analysis and several measure / PMF
lemmas are adapted from kmehltretter82, Prove2Me Claim 5.9 submission
967dd033-4734-433c-91c9-f3b9ea41f15d (Apache-2.0). Here each proposal
and its query depend on the full accepted prefix. The query includes
the likelihood of the previous observations on the same database row.
-/
namespace AdaptiveSQ

structure Stage (Dom V : Type) where
  q : PMF V
  g : V → Dom → ℝ

abbrev Plan (Dom V : Type) (t : ℕ) := Fin t → (Fin t → V) → Stage Dom V
abbrev Kernel (V : Type) (t : ℕ) := (Fin t → V) → Fin t → V → ENNReal

def Legal {Dom V : Type} [MeasurableSpace Dom] {t : ℕ} (M : Plan Dom V t) :=
  ∀ j b v, 0 < (M j b).q v → Measurable ((M j b).g v) ∧ ∀ u, |(M j b).g v u| ≤ 1

def Prefix {V : Type} {t : ℕ} (T : Kernel V t) :=
  ∀ (j : Fin t) b c, (∀ i : Fin t, i.val < j.val → c i = b i) → T b j = T c j

structure Valid {Dom V : Type} [MeasurableSpace Dom] {t : ℕ} (M : Plan Dom V t)
    (P : Measure Dom) (ε : ℝ) (T : Kernel V t) : Prop where
  hist : Prefix T
  mass : ∀ j b, ∑' v, T b j v = 1
  iter : ∀ j b, ∃ s : ℝ, Real.exp (-ε) ≤ s ∧
    (∀ v, ((M j b).q v).toReal * (∫ u, (M j b).g v u ∂P) = s * (T b j v).toReal) ∧
    ∀ v, 0 < (M j b).q v →
      (∫ u, (M j b).g v u ∂P) ∈ Set.Icc (Real.exp (-(2 * ε))) 1
noncomputable def bernoulliPMF (p : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b => if b then ENNReal.ofReal (min 1 (max 0 p)) else ENNReal.ofReal (1 - min 1 (max 0 p)))
    (by
      rw [Fintype.sum_bool]
      have h0 : 0 ≤ min 1 (max 0 p) := le_min zero_le_one (le_max_left 0 p)
      have h1 : 0 ≤ 1 - min 1 (max 0 p) := sub_nonneg.mpr (min_le_left 1 (max 0 p))
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_add h0 h1, add_sub_cancel, ENNReal.ofReal_one])

noncomputable def mixPMF {α : Type*} (p : ℝ) (P_acc P_rej : PMF α) : PMF α :=
  (bernoulliPMF p).bind (fun b => if b then P_acc else P_rej)

lemma mixPMF_apply_of_mem_Icc {α : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_acc P_rej : PMF α) (x : α) :
    mixPMF p P_acc P_rej x =
      ENNReal.ofReal p * P_acc x + ENNReal.ofReal (1 - p) * P_rej x := by
  simp [mixPMF, bernoulliPMF, PMF.bind_apply, tsum_fintype, max_eq_right hp0, min_eq_right hp1]

inductive SimState (Out V : Type) (t : ℕ)
  | active (k : ℕ) (b : Fin t → V) (v : V)
  | done (o : Out)

noncomputable def initStage {Dom Out V : Type} {t : ℕ}
    (_u₀ : Dom) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (k : ℕ) (b : Fin t → V) : PMF (SimState Out V t) :=
  if hk : k < t then
    ((M ⟨k, hk⟩ b).q).map (fun v => SimState.active k b v)
  else
    PMF.pure (SimState.done (outV b))


noncomputable def simAccProb (β : ℝ) (t : ℕ) (ans : ℝ) : ℝ := ans / (1 + simPhi β t)
noncomputable def simAlg {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out) :
    SQAlg Dom Out (SimState Out V t) where
  start := initStage u₀ M outV 0 (fun _ => v₀)
  step s :=
    match s with
    | .done o => .inl o
    | .active k b v =>
      if hk : k < t then
        if _hq : 0 < (M ⟨k, hk⟩ b).q v then
          let g : Dom → ℝ := (M ⟨k, hk⟩ b).g v
          let τ : ℝ := simTolerance ε β t
          let nextKernel : ℝ → PMF (SimState Out V t) := fun ans =>
            mixPMF (simAccProb β t ans)
              (initStage u₀ M outV (k + 1) (Function.update b ⟨k, hk⟩ v))
              (initStage u₀ M outV k b)
          .inr (g, τ, nextKernel)
        else
          .inl (outV b)
      else
        .inl (outV b)

lemma simAlg_asksOnly {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)

    (hM : Legal M) :
    (simAlg u₀ ε β v₀ M outV).AsksOnly (simTolerance ε β t) := by
  intro s g τ' k_next hs
  cases s with
  | done o => simp [simAlg] at hs
  | active k b v =>
    dsimp [simAlg] at hs
    split_ifs at hs with hk hq
    cases hs
    exact ⟨rfl, hM _ _ _ hq⟩

noncomputable def stepsFrom {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ) :
    ℕ → (Out ⊕ List σ) → PMF (Out ⊕ List σ)
  | 0, x => PMF.pure x
  | N + 1, x => (B.next O x).bind (stepsFrom B O N)

lemma stepsFrom_bind_next {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ) :
    ∀ (N : ℕ) (x : Out ⊕ List σ),
      (stepsFrom B O N x).bind (B.next O) = stepsFrom B O (N + 1) x
  | 0, x => by simp [stepsFrom]
  | N + 1, x => by
    rw [stepsFrom, PMF.bind_bind]
    congr 1
    funext y
    exact stepsFrom_bind_next B O N y

lemma run_eq_stepsFrom {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ) :
    ∀ N : ℕ, B.run O N = stepsFrom B O N (.inr [])
  | 0 => rfl
  | N + 1 => by
    rw [SQAlg.run, run_eq_stepsFrom B O N, stepsFrom_bind_next]

lemma stepsFrom_inl {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ) :
    ∀ (N : ℕ) (o : Out), stepsFrom B O N (.inl o) = PMF.pure (.inl o)
  | 0, _ => rfl
  | N + 1, o => by simp [stepsFrom, SQAlg.next, stepsFrom_inl B O N o]

noncomputable def stageLaw {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (k : ℕ) (b : Fin t → V) (h : List (SimState Out V t)) :
    PMF (Out ⊕ List (SimState Out V t)) :=
  (initStage u₀ M outV k b).map (fun s => .inr (s :: h))

noncomputable def stageRun {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    (N : ℕ) (k : ℕ) (b : Fin t → V) (h : List (SimState Out V t)) :
    PMF (Out ⊕ List (SimState Out V t)) :=
  (stageLaw u₀ M outV k b h).bind (stepsFrom (simAlg u₀ ε β v₀ M outV) O N)

lemma run_succ_eq_stageRun {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ) (N : ℕ) :
    (simAlg u₀ ε β v₀ M outV).run O (N + 1) =
      stageRun u₀ ε β v₀ M outV O N 0 (fun _ => v₀) [] := by
  rw [run_eq_stepsFrom]
  rfl

lemma stageRun_zero {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    (k : ℕ) (b : Fin t → V) (h : List (SimState Out V t)) :
    stageRun u₀ ε β v₀ M outV O 0 k b h = stageLaw u₀ M outV k b h := by
  simp [stageRun, stepsFrom]

lemma stageRun_succ {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    (N : ℕ) (k : ℕ) (b : Fin t → V) (h : List (SimState Out V t)) :
    stageRun u₀ ε β v₀ M outV O (N + 1) k b h =
      ((stageLaw u₀ M outV k b h).bind ((simAlg u₀ ε β v₀ M outV).next O)).bind
        (stepsFrom (simAlg u₀ ε β v₀ M outV) O N) := by
  simp [stageRun, stepsFrom, PMF.bind_bind]

lemma stageLaw_bind_next_of_ge {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    {k : ℕ} (hk : ¬ k < t) (b : Fin t → V) (h : List (SimState Out V t)) :
    (stageLaw u₀ M outV k b h).bind ((simAlg u₀ ε β v₀ M outV).next O) =
      PMF.pure (.inl (outV b)) := by
  simp [stageLaw, initStage, hk, SQAlg.next, simAlg]

lemma stageRun_succ_of_ge {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    (N : ℕ) {k : ℕ} (hk : ¬ k < t) (b : Fin t → V) (h : List (SimState Out V t)) :
    stageRun u₀ ε β v₀ M outV O (N + 1) k b h = PMF.pure (.inl (outV b)) := by
  rw [stageRun_succ, stageLaw_bind_next_of_ge u₀ ε β v₀ M outV O hk,
    PMF.pure_bind, stepsFrom_inl]

lemma map_mixPMF_apply {α β : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : PMF α) (f : α → β) (y : β) :
    (mixPMF p P Q).map f y =
      ENNReal.ofReal p * P.map f y + ENNReal.ofReal (1 - p) * Q.map f y := by
  classical
  simp only [PMF.map_apply, mixPMF_apply_of_mem_Icc p hp0 hp1]
  have h1 : ∀ a : α,
      (if y = f a then ENNReal.ofReal p * P a + ENNReal.ofReal (1 - p) * Q a else 0) =
        ENNReal.ofReal p * (if y = f a then P a else 0) +
        ENNReal.ofReal (1 - p) * (if y = f a then Q a else 0) := by
    intro a; split_ifs <;> simp
  simp_rw [h1]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

lemma bind_on_linear {α β : Type*} (D D₁ D₂ : PMF α) (K : α → PMF β) (a₁ a₂ : ENNReal)
    (hD : ∀ x, D x = a₁ * D₁ x + a₂ * D₂ x) (c : β) :
    D.bind K c = a₁ * D₁.bind K c + a₂ * D₂.bind K c := by
  simp only [PMF.bind_apply, hD, add_mul, mul_assoc]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

lemma stageRun_succ_apply_of_lt {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    (N : ℕ) {k : ℕ} (hk : k < t) (b : Fin t → V) (h : List (SimState Out V t))
    (hacc : ∀ v, 0 < (M ⟨k, hk⟩ b).q v →
      0 ≤ simAccProb β t (O (.active k b v :: h)) ∧
      simAccProb β t (O (.active k b v :: h)) ≤ 1)
    (c : Out ⊕ List (SimState Out V t)) :
    stageRun u₀ ε β v₀ M outV O (N + 1) k b h c =
      ∑' v : V,
        ((M ⟨k, hk⟩ b).q v *
          ENNReal.ofReal (simAccProb β t (O (.active k b v :: h))) *
          stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
            (.active k b v :: h) c +
         (M ⟨k, hk⟩ b).q v *
          ENNReal.ofReal (1 - simAccProb β t (O (.active k b v :: h))) *
          stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h) c) := by
  classical
  set B := simAlg u₀ ε β v₀ M outV
  have hL : stageLaw u₀ M outV k b h =
      ((M ⟨k, hk⟩ b).q).map (fun v => .inr (.active k b v :: h)) := by
    simp [stageLaw, initStage, hk, PMF.map_comp, Function.comp_def]
  rw [stageRun_succ, hL, PMF.bind_map, PMF.bind_bind, PMF.bind_apply]
  simp only [Function.comp_def]
  refine tsum_congr fun v => ?_
  by_cases hq : 0 < (M ⟨k, hk⟩ b).q v
  · obtain ⟨ha0, ha1⟩ := hacc v hq
    have hnext : B.next O (.inr (.active k b v :: h)) =
        (mixPMF (simAccProb β t (O (.active k b v :: h)))
          (initStage u₀ M outV (k + 1) (Function.update b ⟨k, hk⟩ v))
          (initStage u₀ M outV k b)).map (fun s' => .inr (s' :: .active k b v :: h)) := by
      simp [B, SQAlg.next, simAlg, hk, hq]
    have hbind : ((B.next O (.inr (.active k b v :: h))).bind (stepsFrom B O N)) c =
        ENNReal.ofReal (simAccProb β t (O (.active k b v :: h))) *
          stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
            (.active k b v :: h) c +
        ENNReal.ofReal (1 - simAccProb β t (O (.active k b v :: h))) *
          stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h) c := by
      rw [hnext]
      exact bind_on_linear _
        (stageLaw u₀ M outV (k + 1) (Function.update b ⟨k, hk⟩ v) (.active k b v :: h))
        (stageLaw u₀ M outV k b (.active k b v :: h))
        (stepsFrom B O N) _ _
        (map_mixPMF_apply _ ha0 ha1 _ _ _) c
    rw [hbind, mul_add, ← mul_assoc, ← mul_assoc]
  · have hzero : (M ⟨k, hk⟩ b).q v = 0 := le_antisymm (not_lt.mp hq) bot_le
    simp [hzero]

/-! ### Part 3: Expected Query Bound -/

noncomputable def qMass {Dom Out σ : Type} (B : SQAlg Dom Out σ) (D : PMF (Out ⊕ List σ)) : ENNReal :=
  D.toOuterMeasure {c | B.Querying c}

lemma qMass_le_one {Dom Out σ : Type} (B : SQAlg Dom Out σ) (D : PMF (Out ⊕ List σ)) :
    qMass B D ≤ 1 := by
  unfold qMass
  calc D.toOuterMeasure {c | B.Querying c}
      ≤ D.toOuterMeasure Set.univ := D.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]

lemma qMass_stageRun_zero_of_ge {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    {k : ℕ} (hk : ¬ k < t) (b : Fin t → V) (h : List (SimState Out V t)) :
    qMass (simAlg u₀ ε β v₀ M outV) (stageRun u₀ ε β v₀ M outV O 0 k b h) = 0 := by
  rw [stageRun_zero]
  simp [qMass, stageLaw, initStage, hk, PMF.toOuterMeasure_pure_apply, SQAlg.Querying, simAlg]

lemma qMass_pure_inl {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out) (o : Out) :
    qMass (simAlg u₀ ε β v₀ M outV) (PMF.pure (.inl o)) = 0 := by
  simp [qMass, PMF.toOuterMeasure_pure_apply, SQAlg.Querying]

lemma qMass_stageRun_succ_of_lt {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    (N : ℕ) {k : ℕ} (hk : k < t) (b : Fin t → V) (h : List (SimState Out V t))
    (hacc : ∀ v, 0 < (M ⟨k, hk⟩ b).q v →
      0 ≤ simAccProb β t (O (.active k b v :: h)) ∧
      simAccProb β t (O (.active k b v :: h)) ≤ 1) :
    qMass (simAlg u₀ ε β v₀ M outV) (stageRun u₀ ε β v₀ M outV O (N + 1) k b h) =
      ∑' v : V,
        ((M ⟨k, hk⟩ b).q v *
          ENNReal.ofReal (simAccProb β t (O (.active k b v :: h))) *
          qMass (simAlg u₀ ε β v₀ M outV)
            (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
              (.active k b v :: h)) +
         (M ⟨k, hk⟩ b).q v *
          ENNReal.ofReal (1 - simAccProb β t (O (.active k b v :: h))) *
          qMass (simAlg u₀ ε β v₀ M outV)
            (stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h))) := by
  classical
  set B := simAlg u₀ ε β v₀ M outV
  unfold qMass
  simp only [PMF.toOuterMeasure_apply]
  have h_ind : ∀ c : Out ⊕ List (SimState Out V t),
      {c | B.Querying c}.indicator (stageRun u₀ ε β v₀ M outV O (N + 1) k b h) c =
      ∑' v : V,
        ((M ⟨k, hk⟩ b).q v *
          ENNReal.ofReal (simAccProb β t (O (.active k b v :: h))) *
          {c | B.Querying c}.indicator
            (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
              (.active k b v :: h)) c +
         (M ⟨k, hk⟩ b).q v *
          ENNReal.ofReal (1 - simAccProb β t (O (.active k b v :: h))) *
          {c | B.Querying c}.indicator
            (stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h)) c) := by
    intro c
    by_cases hc : c ∈ {c | B.Querying c}
    · simp only [Set.indicator_of_mem hc,
        stageRun_succ_apply_of_lt u₀ ε β v₀ M outV O N hk b h hacc c]
    · simp only [Set.indicator_of_notMem hc, mul_zero, add_zero, tsum_zero]
  simp_rw [h_ind]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v => ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

lemma step_weights_sum {W : Type*} (R : PMF W) (acc : W → ℝ)
    (hacc : ∀ w, 0 < R w → 0 ≤ acc w ∧ acc w ≤ 1)
    (hsum : Summable (fun w => (R w).toReal * acc w)) :
    (∑' w, R w * ENNReal.ofReal (acc w) = ENNReal.ofReal (∑' w, (R w).toReal * acc w)) ∧
    (∑' w, R w * ENNReal.ofReal (1 - acc w) = ENNReal.ofReal (1 - ∑' w, (R w).toReal * acc w)) ∧
    0 ≤ (∑' w, (R w).toReal * acc w) ∧ (∑' w, (R w).toReal * acc w) ≤ 1 := by
  set pTerm := ∑' w, (R w).toReal * acc w
  have hterm_eq : ∀ w, R w * ENNReal.ofReal (acc w) = ENNReal.ofReal ((R w).toReal * acc w) := by
    intro w
    by_cases hw : 0 < R w
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top R w)]
    · have hz : R w = 0 := le_antisymm (not_lt.mp hw) bot_le
      simp [hz]
  have hterm_nonneg : ∀ w, 0 ≤ (R w).toReal * acc w := by
    intro w
    by_cases hw : 0 < R w
    · exact mul_nonneg ENNReal.toReal_nonneg (hacc w hw).1
    · have hz : R w = 0 := le_antisymm (not_lt.mp hw) bot_le
      simp [hz]
  have hp0 : 0 ≤ pTerm := tsum_nonneg hterm_nonneg
  have h1 : ∑' w, R w * ENNReal.ofReal (acc w) = ENNReal.ofReal pTerm := by
    simp_rw [hterm_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hsum).symm
  have h_add : (∑' w, R w * ENNReal.ofReal (acc w)) + (∑' w, R w * ENNReal.ofReal (1 - acc w)) = 1 := by
    rw [← ENNReal.tsum_add]
    have hpt : ∀ w, R w * ENNReal.ofReal (acc w) + R w * ENNReal.ofReal (1 - acc w) = R w := by
      intro w
      by_cases hw : 0 < R w
      · obtain ⟨ha0, ha1⟩ := hacc w hw
        rw [← mul_add, ← ENNReal.ofReal_add ha0 (sub_nonneg.mpr ha1), add_sub_cancel,
          ENNReal.ofReal_one, mul_one]
      · have hz : R w = 0 := le_antisymm (not_lt.mp hw) bot_le
        simp [hz]
    simp_rw [hpt]
    exact PMF.tsum_coe R
  have hp1 : pTerm ≤ 1 := by
    have hle : ENNReal.ofReal pTerm ≤ 1 := by
      rw [← h1, ← h_add]
      exact le_self_add
    exact ENNReal.ofReal_le_one.mp hle
  have h2 : ∑' w, R w * ENNReal.ofReal (1 - acc w) = ENNReal.ofReal (1 - pTerm) := by
    have h_eq : (∑' w, R w * ENNReal.ofReal (1 - acc w)) + ENNReal.ofReal pTerm =
        ENNReal.ofReal (1 - pTerm) + ENNReal.ofReal pTerm := by
      calc (∑' w, R w * ENNReal.ofReal (1 - acc w)) + ENNReal.ofReal pTerm
          = ENNReal.ofReal pTerm + ∑' w, R w * ENNReal.ofReal (1 - acc w) := add_comm _ _
        _ = (∑' w, R w * ENNReal.ofReal (acc w)) + ∑' w, R w * ENNReal.ofReal (1 - acc w) := by rw [h1]
        _ = 1 := h_add
        _ = ENNReal.ofReal (1 - pTerm + pTerm) := by rw [sub_add_cancel, ENNReal.ofReal_one]
        _ = ENNReal.ofReal (1 - pTerm) + ENNReal.ofReal pTerm :=
            ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0
    calc ∑' w, R w * ENNReal.ofReal (1 - acc w)
        = (ENNReal.ofReal (1 - pTerm) + ENNReal.ofReal pTerm) - ENNReal.ofReal pTerm :=
          ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h_eq
      _ = ENNReal.ofReal (1 - pTerm) := ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top
  exact ⟨h1, h2, hp0, hp1⟩

lemma valid_step_props {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (P : Measure Dom) [IsProbabilityMeasure P]
    (_hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 1 ≤ t)
    (T : Kernel V t) (ok : Valid M P ε T)
    (O : List (SimState Out V t) → ℝ)
    (hO : (simAlg u₀ ε β v₀ M outV).IsValidOracle P O)
    {k : ℕ} (hk : k < t) (b : Fin t → V) (h : List (SimState Out V t)) :
    let acc : V → ℝ := fun v => simAccProb β t (O (.active k b v :: h))
    let q := (M ⟨k,hk⟩ b).q
    let pTerm : ℝ := ∑' v, (q v).toReal * acc v
    (∀ v, 0 < q v → 0 ≤ acc v ∧ acc v ≤ 1) ∧
    Summable (fun v => (q v).toReal * acc v) ∧
    (1 / 2) * Real.exp (-ε) ≤ pTerm ∧ pTerm ≤ 1 ∧
    ∀ v, ENNReal.ofReal pTerm * ENNReal.ofReal (1 - 3 * simPhi β t) * T b ⟨k,hk⟩ v ≤
      q v * ENNReal.ofReal (acc v) := by
  intro acc q pTerm
  let j : Fin t := ⟨k,hk⟩
  let p := fun v => (T b j v).toReal
  let g := (M j b).g
  let E := fun v => ∫ u, g v u ∂P
  let φ := simPhi β t
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hφ : 0 < φ := by unfold φ simPhi; positivity
  have hφ' : φ ≤ 1 / 3 := by
    unfold φ simPhi
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfn : ∀ v, T b j v ≠ ⊤ := by
    intro v
    exact ne_of_lt (lt_of_le_of_lt ((ENNReal.le_tsum v).trans (ok.mass j b).le) ENNReal.one_lt_top)
  have hpsum : Summable p := ENNReal.summable_toReal (by rw [ok.mass j b]; exact ENNReal.one_ne_top)
  have hp1 : ∑' v, p v = 1 := by
    unfold p
    rw [← ENNReal.tsum_toReal_eq hfn, ok.mass j b, ENNReal.toReal_one]
  obtain ⟨s, hs, heq, hE⟩ := ok.iter j b
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs
  let d := (1 - φ) / (1 + φ)
  have hd : 1 / 2 ≤ d := by unfold d; rw [le_div_iff₀ (by positivity)]; linarith
  have hd' : 1 - 3 * φ ≤ d := by unfold d; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hbound : ∀ v, 0 < q v → d * E v ≤ acc v ∧ acc v ≤ E v := by
    intro v hv
    have hstep : (simAlg u₀ ε β v₀ M outV).step (.active k b v) =
        .inr (g v, simTolerance ε β t,
          fun ans => mixPMF (simAccProb β t ans)
            (initStage u₀ M outV (k + 1) (Function.update b j v))
            (initStage u₀ M outV k b)) := by
      change 0 < (M ⟨k,hk⟩ b).q v at hv
      simp [simAlg, hk, hv, g, j]
    have hans : |O (.active k b v :: h) - E v| ≤ simTolerance ε β t := hO _ h _ _ _ hstep
    have hτ : simTolerance ε β t = φ * Real.exp (-(2 * ε)) := by
      unfold simTolerance φ simPhi
      rw [Real.exp_neg]
      field_simp
    rw [hτ] at hans
    obtain ⟨ha,hb⟩ := abs_le.mp (hans.trans (mul_le_mul_of_nonneg_left (hE v hv).1 hφ.le))
    change d * E v ≤ O (.active k b v :: h) / (1+φ) ∧ O (.active k b v :: h) / (1+φ) ≤ E v
    unfold d
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ (by positivity)]
    unfold E g j at *
    constructor <;> linarith
  have hacc : ∀ v, 0 < q v → 0 ≤ acc v ∧ acc v ≤ 1 := by
    intro v hv
    exact ⟨(mul_nonneg (by linarith : 0 ≤ d) ((Real.exp_pos _).le.trans (hE v hv).1)).trans
      (hbound v hv).1, (hbound v hv).2.trans (hE v hv).2⟩
  have hpair : ∀ v, d * s * p v ≤ (q v).toReal * acc v ∧ (q v).toReal * acc v ≤ s * p v := by
    intro v
    have he : (q v).toReal * E v = s * p v := heq v
    rw [mul_assoc, ← he, mul_left_comm]
    by_cases hv : 0 < q v
    · exact ⟨mul_le_mul_of_nonneg_left (hbound v hv).1 ENNReal.toReal_nonneg,
        mul_le_mul_of_nonneg_left (hbound v hv).2 ENNReal.toReal_nonneg⟩
    · have hz : q v = 0 := le_antisymm (not_lt.mp hv) bot_le
      simp [hz]
  have hsum : Summable (fun v => (q v).toReal * acc v) :=
    Summable.of_nonneg_of_le
      (fun v => (mul_nonneg (mul_nonneg (by linarith : 0 ≤ d) hs0.le) ENNReal.toReal_nonneg).trans
        (hpair v).1) (fun v => (hpair v).2) (hpsum.mul_left s)
  have hlo : d * s ≤ pTerm := by
    have h' := (hpsum.mul_left (d*s)).tsum_le_tsum (fun v => (hpair v).1) hsum
    rwa [tsum_mul_left, hp1, mul_one] at h'
  have hhi : pTerm ≤ s := by
    have h' := hsum.tsum_le_tsum (fun v => (hpair v).2) (hpsum.mul_left s)
    rwa [tsum_mul_left, hp1, mul_one] at h'
  obtain ⟨_, _, hp0, hpmax⟩ := step_weights_sum q acc hacc hsum
  refine ⟨hacc, hsum, (mul_le_mul hd hs (Real.exp_pos _).le (by linarith)).trans hlo, hpmax, ?_⟩
  intro v
  have hc : 0 ≤ 1 - 3 * φ := by linarith
  have hterm : pTerm * (1 - 3 * φ) ≤ d * s := by
    rw [mul_comm]
    exact mul_le_mul hd' hhi hp0 (by linarith)
  have hfin := hfn v
  rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul (mul_nonneg hp0 hc),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top q v), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hterm ENNReal.toReal_nonneg).trans
    (hpair v).1)

lemma qSum_stageRun_le {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (P : Measure Dom) [IsProbabilityMeasure P]
    (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 1 ≤ t)
    (T : Kernel V t)
    (ok : Valid M P ε T)
    (O : List (SimState Out V t) → ℝ)
    (hO : (simAlg u₀ ε β v₀ M outV).IsValidOracle P O) :
    ∀ (K : ℕ) (k : ℕ) (b : Fin t → V) (h : List (SimState Out V t)),
      ∑ m ∈ Finset.range K,
        qMass (simAlg u₀ ε β v₀ M outV) (stageRun u₀ ε β v₀ M outV O m k b h) ≤
        ENNReal.ofReal (2 * ((t - k : ℕ) : ℝ) * Real.exp ε)
  | 0, _, _, _ => by simp
  | K + 1, k, b, h => by
    set B := simAlg u₀ ε β v₀ M outV
    rw [Finset.sum_range_succ']
    by_cases hk : k < t
    · obtain ⟨hacc, hsum, hp_lo, _, _⟩ :=
        valid_step_props u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO hk b h
      set acc : V → ℝ := fun v => simAccProb β t (O (.active k b v :: h))
      obtain ⟨hw1, hw2, hp0, hp1⟩ := step_weights_sum ((M ⟨k, hk⟩ b).q) acc hacc hsum
      set pTerm : ℝ := ∑' v, ((M ⟨k, hk⟩ b).q v).toReal * acc v
      have h_step : ∀ m : ℕ,
          qMass B (stageRun u₀ ε β v₀ M outV O (m + 1) k b h) =
            ∑' v : V,
              ((M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v) *
                qMass B (stageRun u₀ ε β v₀ M outV O m (k + 1) (Function.update b ⟨k, hk⟩ v)
                  (.active k b v :: h)) +
               (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) *
                qMass B (stageRun u₀ ε β v₀ M outV O m k b (.active k b v :: h))) :=
        fun m => qMass_stageRun_succ_of_lt u₀ ε β v₀ M outV O m hk b h hacc
      have h_inner_le : ∀ v : V,
          (∑ m ∈ Finset.range K,
            ((M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v) *
              qMass B (stageRun u₀ ε β v₀ M outV O m (k + 1) (Function.update b ⟨k, hk⟩ v)
                (.active k b v :: h)) +
             (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) *
              qMass B (stageRun u₀ ε β v₀ M outV O m k b (.active k b v :: h)))) ≤
          (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v) *
            ENNReal.ofReal (2 * ((t - (k + 1) : ℕ) : ℝ) * Real.exp ε) +
          (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) *
            ENNReal.ofReal (2 * ((t - k : ℕ) : ℝ) * Real.exp ε) := by
        intro v
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (qSum_stageRun_le u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO K (k + 1) _ _) zero_le)
          (mul_le_mul_of_nonneg_left
            (qSum_stageRun_le u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO K k _ _) zero_le)
      have h_tsum_le :
          (∑ m ∈ Finset.range K, qMass B (stageRun u₀ ε β v₀ M outV O (m + 1) k b h)) ≤
          ENNReal.ofReal pTerm * ENNReal.ofReal (2 * ((t - (k + 1) : ℕ) : ℝ) * Real.exp ε) +
          ENNReal.ofReal (1 - pTerm) * ENNReal.ofReal (2 * ((t - k : ℕ) : ℝ) * Real.exp ε) := by
        simp_rw [h_step]
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine (ENNReal.tsum_le_tsum h_inner_le).trans ?_
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hw1, hw2]
      calc (∑ m ∈ Finset.range K, qMass B (stageRun u₀ ε β v₀ M outV O (m + 1) k b h)) +
            qMass B (stageRun u₀ ε β v₀ M outV O 0 k b h)
          ≤ (ENNReal.ofReal pTerm * ENNReal.ofReal (2 * ((t - (k + 1) : ℕ) : ℝ) * Real.exp ε) +
             ENNReal.ofReal (1 - pTerm) * ENNReal.ofReal (2 * ((t - k : ℕ) : ℝ) * Real.exp ε)) +
            ENNReal.ofReal 1 := by
              rw [ENNReal.ofReal_one]
              exact add_le_add h_tsum_le (qMass_le_one B _)
        _ = ENNReal.ofReal
            (pTerm * (2 * ((t - (k + 1) : ℕ) : ℝ) * Real.exp ε) +
             (1 - pTerm) * (2 * ((t - k : ℕ) : ℝ) * Real.exp ε) + 1) := by
              have hA0 : 0 ≤ 2 * ((t - (k + 1) : ℕ) : ℝ) * Real.exp ε := by positivity
              have hB0 : 0 ≤ 2 * ((t - k : ℕ) : ℝ) * Real.exp ε := by positivity
              rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
                ← ENNReal.ofReal_add (mul_nonneg hp0 hA0) (mul_nonneg (sub_nonneg.mpr hp1) hB0),
                ← ENNReal.ofReal_add (by positivity) zero_le_one]
        _ ≤ ENNReal.ofReal (2 * ((t - k : ℕ) : ℝ) * Real.exp ε) := by
              apply ENNReal.ofReal_le_ofReal
              have hsub_nat : t - k = (t - (k + 1)) + 1 := by omega
              have hsub : ((t - k : ℕ) : ℝ) = ((t - (k + 1) : ℕ) : ℝ) + 1 := by
                exact_mod_cast hsub_nat
              have hpe : 1 ≤ 2 * pTerm * Real.exp ε := by
                have h1 := mul_le_mul_of_nonneg_right hp_lo (Real.exp_pos ε).le
                have h2 : 1 / 2 * Real.exp (-ε) * Real.exp ε = 1 / 2 := by
                  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
                linarith
              rw [hsub]
              linarith
    · have h0 : qMass B (stageRun u₀ ε β v₀ M outV O 0 k b h) = 0 :=
        qMass_stageRun_zero_of_ge u₀ ε β v₀ M outV O hk b h
      have hsucc : ∀ m, qMass B (stageRun u₀ ε β v₀ M outV O (m + 1) k b h) = 0 := by
        intro m
        rw [stageRun_succ_of_ge u₀ ε β v₀ M outV O m hk, qMass_pure_inl]
      simp only [h0, hsucc, Finset.sum_const_zero, add_zero, zero_le]

lemma expectedQueries_simAlg_le {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (P : Measure Dom) [IsProbabilityMeasure P]
    (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 1 ≤ t)
    (T : Kernel V t)
    (ok : Valid M P ε T)
    (O : List (SimState Out V t) → ℝ)
    (hO : (simAlg u₀ ε β v₀ M outV).IsValidOracle P O) :
    (simAlg u₀ ε β v₀ M outV).expectedQueries O ≤
      ENNReal.ofReal (2 * t * Real.exp ε) := by
  let B := simAlg u₀ ε β v₀ M outV
  unfold SQAlg.expectedQueries
  refine ENNReal.tsum_le_of_sum_range_le fun K => ?_
  rcases K with _ | K
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : (B.run O 0).toOuterMeasure {c | B.Querying c} = 0 := by
      simp [SQAlg.run, PMF.toOuterMeasure_pure_apply, SQAlg.Querying]
    rw [h0, add_zero]
    simp_rw [run_succ_eq_stageRun u₀ ε β v₀ M outV O]
    have hle := qSum_stageRun_le u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO
      K 0 (fun _ => v₀) []
    rw [Nat.sub_zero] at hle
    exact hle

/-! ### Part 4: Output Probability Lower Bound -/

noncomputable def notDoneMass {Out σ : Type} (D : PMF (Out ⊕ List σ)) : ENNReal :=
  ∑' x : List σ, D (.inr x)

lemma notDoneMass_stageRun_zero {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    (k : ℕ) (b : Fin t → V) (h : List (SimState Out V t)) :
    notDoneMass (stageRun u₀ ε β v₀ M outV O 0 k b h) = 1 := by
  rw [stageRun_zero]
  have h_all : ∑' c : Out ⊕ List (SimState Out V t), stageLaw u₀ M outV k b h c = 1 :=
    PMF.tsum_coe _
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable] at h_all
  have h_inl : (∑' o : Out, stageLaw u₀ M outV k b h (.inl o)) = 0 := by
    simp [stageLaw, PMF.map_apply]
  rw [h_inl, zero_add] at h_all
  exact h_all

lemma notDoneMass_stageRun_succ_of_lt {Dom Out V : Type} {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (O : List (SimState Out V t) → ℝ)
    (N : ℕ) {k : ℕ} (hk : k < t) (b : Fin t → V) (h : List (SimState Out V t))
    (hacc : ∀ v, 0 < (M ⟨k, hk⟩ b).q v →
      0 ≤ simAccProb β t (O (.active k b v :: h)) ∧
      simAccProb β t (O (.active k b v :: h)) ≤ 1) :
    notDoneMass (stageRun u₀ ε β v₀ M outV O (N + 1) k b h) =
      ∑' v : V,
        ((M ⟨k, hk⟩ b).q v *
          ENNReal.ofReal (simAccProb β t (O (.active k b v :: h))) *
          notDoneMass (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
            (.active k b v :: h)) +
         (M ⟨k, hk⟩ b).q v *
          ENNReal.ofReal (1 - simAccProb β t (O (.active k b v :: h))) *
          notDoneMass (stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h))) := by
  unfold notDoneMass
  simp_rw [stageRun_succ_apply_of_lt u₀ ε β v₀ M outV O N hk b h hacc]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v => ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

noncomputable def targetMass {Out V : Type} {t : ℕ}
    (T : Kernel V t) (outV : (Fin t → V) → Out)
    (k : ℕ) (b : Fin t → V) (o : Out) : ENNReal :=
  by
    classical
    exact ∑' b' : Fin t → V,
      if outV b' = o ∧ ∀ j : Fin t, j.val < k → b' j = b j then
        ∏ j : Fin t, (if k ≤ j.val then T b' j (b' j) else 1)
      else 0

lemma targetMass_of_ge {Out V : Type} {t : ℕ}
    (T : Kernel V t) (outV : (Fin t → V) → Out)
    {k : ℕ} (hk : ¬ k < t) (b : Fin t → V) (o : Out) :
    targetMass T outV k b o = by classical exact if outV b = o then 1 else 0 := by
  classical
  unfold targetMass
  have h_cond : ∀ b' : Fin t → V,
      (if outV b' = o ∧ ∀ j : Fin t, j.val < k → b' j = b j then
        ∏ j : Fin t, (if k ≤ j.val then T b' j (b' j) else 1)
      else 0) = if b' = b then (if outV b = o then 1 else 0) else 0 := by
    intro b'
    have hlt : ∀ j : Fin t, j.val < k := fun j => lt_of_lt_of_le j.isLt (not_lt.mp hk)
    have hge : ∀ j : Fin t, ¬ k ≤ j.val := fun j => not_le.mpr (hlt j)
    have h_eq : (∀ j : Fin t, j.val < k → b' j = b j) ↔ b' = b := by
      simp [hlt, funext_iff]
    simp [hge, h_eq]
    by_cases hb : b' = b <;> simp [hb]
  simp_rw [h_cond, tsum_ite_eq]

lemma targetMass_of_lt {Out V : Type} {t : ℕ}
    (T : Kernel V t) (outV : (Fin t → V) → Out)
    (hist : Prefix T) {k : ℕ} (hk : k < t) (b : Fin t → V) (o : Out) :
    targetMass T outV k b o =
      ∑' v : V, T b ⟨k, hk⟩ v *
        targetMass T outV (k + 1) (Function.update b ⟨k, hk⟩ v) o := by
  classical
  unfold targetMass
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b' => ?_
  have h_inner : ∀ v : V,
      T b ⟨k, hk⟩ v *
        (if outV b' = o ∧ ∀ j : Fin t, j.val < k + 1 → b' j = Function.update b ⟨k, hk⟩ v j then
          ∏ j : Fin t, (if k + 1 ≤ j.val then T b' j (b' j) else 1)
        else 0) =
      if v = b' ⟨k, hk⟩ then
        (if outV b' = o ∧ ∀ j : Fin t, j.val < k → b' j = b j then
          ∏ j : Fin t, (if k ≤ j.val then T b' j (b' j) else 1)
        else 0)
      else 0 := by
    intro v
    have h_upd_iff :
        (∀ j : Fin t, j.val < k + 1 → b' j = Function.update b ⟨k, hk⟩ v j) ↔
          v = b' ⟨k, hk⟩ ∧ (∀ j : Fin t, j.val < k → b' j = b j) := by
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · have hk1 := h ⟨k, hk⟩ (Nat.lt_succ_self k)
          simpa using hk1.symm
        · have hj1 := h j (Nat.lt_succ_of_lt hj)
          have hne : j ≠ ⟨k, hk⟩ := Fin.ne_of_lt hj
          rwa [Function.update_of_ne hne] at hj1
      · rintro ⟨rfl, hj_lt⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hne : j ≠ ⟨k, hk⟩ := Fin.ne_of_lt hlt
          rw [Function.update_of_ne hne]
          exact hj_lt j hlt
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext heq
          subst hjeq
          simp
    have h_prod :
        T b' ⟨k, hk⟩ (b' ⟨k, hk⟩) *
          (∏ j : Fin t, (if k + 1 ≤ j.val then T b' j (b' j) else 1)) =
        ∏ j : Fin t, (if k ≤ j.val then T b' j (b' j) else 1) := by
      have hL := Finset.mul_prod_erase Finset.univ
        (fun j : Fin t => if k + 1 ≤ j.val then T b' j (b' j) else 1)
        (Finset.mem_univ (⟨k, hk⟩ : Fin t))
      have hR := Finset.mul_prod_erase Finset.univ
        (fun j : Fin t => if k ≤ j.val then T b' j (b' j) else 1)
        (Finset.mem_univ (⟨k, hk⟩ : Fin t))
      rw [← hL, ← hR]
      have hk1 : ¬ k + 1 ≤ (⟨k, hk⟩ : Fin t).val := by simp
      have hk0 : k ≤ (⟨k, hk⟩ : Fin t).val := le_rfl
      simp only [hk1, hk0, ite_false, ite_true, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j.val ≠ k := fun hval =>
        (Finset.ne_of_mem_erase hj) (Fin.ext hval)
      have h_iff : k + 1 ≤ j.val ↔ k ≤ j.val := by omega
      simp [h_iff]
    simp only [h_upd_iff]
    by_cases hv : v = b' ⟨k, hk⟩
    · subst hv
      by_cases hcond : outV b' = o ∧ ∀ j : Fin t, j.val < k → b' j = b j
      · simp only [hcond, true_and, ite_true]
        rw [if_pos hcond.2, if_pos hcond.2, hist ⟨k,hk⟩ b b' hcond.2, h_prod]
      · simp [hcond]
    · simp [hv]
  simp_rw [h_inner, tsum_ite_eq]

lemma targetMass_tsum_aux {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε : ℝ) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (P : Measure Dom) [IsProbabilityMeasure P]
    (T : Kernel V t)
    (ok : Valid M P ε T) :
    ∀ (m : ℕ) (k : ℕ), t - k = m → ∀ b : Fin t → V,
      ∑' o : Out, targetMass T outV k b o = 1
  | 0, k, hm, b => by
    classical
    have hk : ¬ k < t := by omega
    simp_rw [targetMass_of_ge T outV hk b]
    simp
  | m + 1, k, hm, b => by
    have hk : k < t := by omega
    have hm' : t - (k + 1) = m := by omega
    simp_rw [targetMass_of_lt T outV ok.hist hk b]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left,
      targetMass_tsum_aux u₀ ε M outV P T ok m (k + 1) hm', mul_one]
    exact ok.mass ⟨k, hk⟩ b

lemma targetMass_tsum {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε : ℝ) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (P : Measure Dom) [IsProbabilityMeasure P]
    (T : Kernel V t)
    (ok : Valid M P ε T) (k : ℕ) (b : Fin t → V) :
    ∑' o : Out, targetMass T outV k b o = 1 :=
  targetMass_tsum_aux u₀ ε M outV P T ok (t - k) k rfl b

lemma targetMass_le_one {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε : ℝ) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (P : Measure Dom) [IsProbabilityMeasure P]
    (T : Kernel V t)
    (ok : Valid M P ε T) (k : ℕ) (b : Fin t → V) (o : Out) :
    targetMass T outV k b o ≤ 1 :=
  (ENNReal.le_tsum o).trans (targetMass_tsum u₀ ε M outV P T ok k b).le

lemma stageRun_output_lower_bound {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (P : Measure Dom) [IsProbabilityMeasure P]
    (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 1 ≤ t)
    (T : Kernel V t)
    (ok : Valid M P ε T)
    (O : List (SimState Out V t) → ℝ)
    (hO : (simAlg u₀ ε β v₀ M outV).IsValidOracle P O) (o : Out) :
    ∀ (N : ℕ) (k : ℕ) (b : Fin t → V) (h : List (SimState Out V t)),
      ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - k)) * targetMass T outV k b o ≤
        stageRun u₀ ε β v₀ M outV O N k b h (.inl o) +
        notDoneMass (stageRun u₀ ε β v₀ M outV O N k b h)
  | 0, k, b, h => by
    rw [notDoneMass_stageRun_zero]
    have htr : (0 : ℝ) < t := by exact_mod_cast ht
    have hφ0 : 0 ≤ simPhi β t := by
      unfold simPhi; positivity
    have hφ3 : simPhi β t ≤ 1 / 3 := by
      unfold simPhi; have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hpow : (1 - 3 * simPhi β t) ^ (t - k) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    calc ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - k)) * targetMass T outV k b o
        ≤ 1 * 1 := mul_le_mul (ENNReal.ofReal_le_one.mpr hpow)
          (targetMass_le_one u₀ ε M outV P T ok k b o) zero_le zero_le
      _ = 1 := mul_one 1
      _ ≤ stageRun u₀ ε β v₀ M outV O 0 k b h (.inl o) + 1 := le_add_self
  | N + 1, k, b, h => by
    classical
    by_cases hk : k < t
    · obtain ⟨hacc, hsum, hp_lo, _, hratio⟩ :=
        valid_step_props u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO hk b h
      set acc : V → ℝ := fun v => simAccProb β t (O (.active k b v :: h))
      obtain ⟨_, hw2, hp0, hp1⟩ := step_weights_sum ((M ⟨k, hk⟩ b).q) acc hacc hsum
      set pTerm : ℝ := ∑' v, ((M ⟨k, hk⟩ b).q v).toReal * acc v
      have hp_pos : 0 < pTerm := lt_of_lt_of_le (by positivity) hp_lo
      have htr : (0 : ℝ) < t := by exact_mod_cast ht
      have hφ0 : 0 ≤ simPhi β t := by
        unfold simPhi; positivity
      have hφ3 : simPhi β t ≤ 1 / 3 := by
        unfold simPhi; have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h1m3φ : 0 ≤ 1 - 3 * simPhi β t := by linarith
      rw [stageRun_succ_apply_of_lt u₀ ε β v₀ M outV O N hk b h hacc (.inl o),
        notDoneMass_stageRun_succ_of_lt u₀ ε β v₀ M outV O N hk b h hacc,
        ← ENNReal.tsum_add]
      have h_acc_ge := hratio
      have h_sub_succ : t - k = (t - (k + 1)) + 1 := by omega
      have h_pow_split :
          ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - k)) =
            ENNReal.ofReal (1 - 3 * simPhi β t) *
              ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - (k + 1))) := by
        rw [h_sub_succ, pow_succ', ENNReal.ofReal_mul h1m3φ]
      set L := ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - k)) * targetMass T outV k b o
      have h_term_ge : ∀ v : V,
          ENNReal.ofReal pTerm * ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - k)) *
            (T b ⟨k, hk⟩ v *
              targetMass T outV (k + 1) (Function.update b ⟨k, hk⟩ v) o) +
          (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) * L ≤
          ((M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v) *
            stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
              (.active k b v :: h) (.inl o) +
           (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) *
            stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h) (.inl o)) +
          ((M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v) *
            notDoneMass (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
              (.active k b v :: h)) +
           (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) *
            notDoneMass (stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h))) := by
        intro v
        have ih1 := stageRun_output_lower_bound u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO o
          N (k + 1) (Function.update b ⟨k, hk⟩ v) (.active k b v :: h)
        have ih2 := stageRun_output_lower_bound u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO o
          N k b (.active k b v :: h)
        have h_rearr :
            ((M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v) *
              stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
                (.active k b v :: h) (.inl o) +
             (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) *
              stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h) (.inl o)) +
            ((M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v) *
              notDoneMass (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
                (.active k b v :: h)) +
             (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) *
              notDoneMass (stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h))) =
            (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v) *
              (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
                (.active k b v :: h) (.inl o) +
               notDoneMass (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
                (.active k b v :: h))) +
            (M ⟨k, hk⟩ b).q v * ENNReal.ofReal (1 - acc v) *
              (stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h) (.inl o) +
               notDoneMass (stageRun u₀ ε β v₀ M outV O N k b (.active k b v :: h))) := by ring
        rw [h_rearr]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left ih2 zero_le)
        calc ENNReal.ofReal pTerm * ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - k)) *
              (T b ⟨k, hk⟩ v *
                targetMass T outV (k + 1) (Function.update b ⟨k, hk⟩ v) o)
            = (ENNReal.ofReal pTerm * ENNReal.ofReal (1 - 3 * simPhi β t) * T b ⟨k, hk⟩ v) *
              (ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - (k + 1))) *
                targetMass T outV (k + 1) (Function.update b ⟨k, hk⟩ v) o) := by
                rw [h_pow_split]; ring
          _ ≤ ((M ⟨k, hk⟩ b).q v * ENNReal.ofReal (acc v)) *
              (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
                (.active k b v :: h) (.inl o) +
               notDoneMass (stageRun u₀ ε β v₀ M outV O N (k + 1) (Function.update b ⟨k, hk⟩ v)
                (.active k b v :: h))) :=
                mul_le_mul (h_acc_ge v) ih1 zero_le zero_le
      refine le_trans ?_ (ENNReal.tsum_le_tsum h_term_ge)
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ← targetMass_of_lt T outV ok.hist hk b o,
        ENNReal.tsum_mul_right, hw2]
      have hp_sum1 : ENNReal.ofReal pTerm + ENNReal.ofReal (1 - pTerm) = 1 := by
        rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
      exact le_of_eq <| calc L = 1 * L := (one_mul L).symm
        _ = (ENNReal.ofReal pTerm + ENNReal.ofReal (1 - pTerm)) * L := by rw [hp_sum1]
        _ = ENNReal.ofReal pTerm *
              (ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - k)) * targetMass T outV k b o) +
            ENNReal.ofReal (1 - pTerm) * L := by rw [add_mul]
        _ = ENNReal.ofReal pTerm * ENNReal.ofReal ((1 - 3 * simPhi β t) ^ (t - k)) *
              targetMass T outV k b o +
            ENNReal.ofReal (1 - pTerm) * L := by rw [mul_assoc]
    · have hsub : t - k = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hk)
      rw [hsub, pow_zero, ENNReal.ofReal_one, one_mul, targetMass_of_ge T outV hk b o,
        stageRun_succ_of_ge u₀ ε β v₀ M outV O N hk b h]
      by_cases ho : outV b = o
      · subst ho
        simp
      · have hne : o ≠ outV b := Ne.symm ho
        simp [ho, hne]

/-! ### Part 5: Connecting `notDoneMass` to `qMass` and Passing to `outputLaw` -/

lemma next_inr_nil {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ) (c : Out ⊕ List σ) :
    B.next O c (.inr []) = 0 := by
  rcases c with o | (_ | ⟨s, h⟩)
  · simp [SQAlg.next]
  · simp [SQAlg.next, PMF.map_apply]
  · dsimp [SQAlg.next]
    rcases B.step s with o | ⟨g, τ, k⟩ <;> simp [PMF.map_apply]

lemma run_inr_nil_of_pos {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    B.run O N (.inr []) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  simp [SQAlg.run, PMF.bind_apply, next_inr_nil]

lemma notDoneMass_next_le {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ)
    (c : Out ⊕ List σ) (hc : c ≠ .inr []) :
    notDoneMass (B.next O c) ≤ by classical exact if B.Querying c then 1 else 0 := by
  classical
  rcases c with o | (_ | ⟨s, h⟩)
  · simp [notDoneMass, SQAlg.next, SQAlg.Querying]
  · exact (hc rfl).elim
  · rcases hstep : B.step s with o | ⟨g, τ, k⟩
    · simp [notDoneMass, SQAlg.next, SQAlg.Querying, hstep]
    · simp only [SQAlg.next, SQAlg.Querying, hstep, Sum.isRight_inr, ite_true]
      set D : PMF (Out ⊕ List σ) := (k (O (s :: h))).map (fun s' => Sum.inr (s' :: s :: h))
      calc notDoneMass D
          ≤ ∑' y : Out ⊕ List σ, D y :=
            ENNReal.tsum_comp_le_tsum_of_injective Sum.inr_injective D
        _ = 1 := PMF.tsum_coe D

lemma notDoneMass_run_succ_le_qMass {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    notDoneMass (B.run O (N + 1)) ≤ qMass B (B.run O N) := by
  classical
  unfold notDoneMass qMass
  simp only [SQAlg.run, PMF.bind_apply, PMF.toOuterMeasure_apply]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases hc : c = .inr []
  · subst hc
    rw [run_inr_nil_of_pos B O hN, zero_mul]
    exact zero_le
  · refine (mul_le_mul_of_nonneg_left (notDoneMass_next_le B O c hc) zero_le).trans ?_
    by_cases hq : B.Querying c
    · simp [hq]
    · simp [hq]

lemma le_of_le_add_of_tsum_ne_top {L U : ENNReal} {a : ℕ → ENNReal}
    (ha : ∑' n, a n ≠ ⊤) (h : ∀ n ≥ 1, L ≤ U + a n) : L ≤ U := by
  by_contra! hlt
  have h1 : ∑' _ : ℕ, (L - U) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (tsub_pos_of_lt hlt).ne'
  have h2 : ∑' _ : ℕ, (L - U) ≤ ∑' n : ℕ, a n :=
    (ENNReal.tsum_le_tsum fun n => tsub_le_iff_left.mpr (h (n + 1) (Nat.le_add_left 1 n))).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) a)
  exact ha (top_unique (h1 ▸ h2))

lemma outputLaw_simAlg_ge {Dom Out V : Type} [MeasurableSpace Dom] {t : ℕ}
    (u₀ : Dom) (ε β : ℝ) (v₀ : V) (M : Plan Dom V t) (outV : (Fin t → V) → Out)
    (P : Measure Dom) [IsProbabilityMeasure P]
    (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 1 ≤ t)
    (T : Kernel V t)
    (ok : Valid M P ε T)
    (O : List (SimState Out V t) → ℝ)
    (hO : (simAlg u₀ ε β v₀ M outV).IsValidOracle P O) (o : Out) :
    ENNReal.ofReal ((1 - 3 * simPhi β t) ^ t) * targetMass T outV 0 (fun _ => v₀) o ≤
      (simAlg u₀ ε β v₀ M outV).outputLaw O o := by
  let B := simAlg u₀ ε β v₀ M outV
  have h_qsum_ne_top : ∑' N : ℕ, qMass B (B.run O N) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt
      (expectedQueries_simAlg_le u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO)
      ENNReal.ofReal_lt_top)
  refine le_of_le_add_of_tsum_ne_top h_qsum_ne_top fun N hN => ?_
  have h_lb := stageRun_output_lower_bound u₀ ε β v₀ M outV P hε hβ hβ1 ht T ok O hO o
    N 0 (fun _ => v₀) []
  rw [Nat.sub_zero, ← run_succ_eq_stageRun] at h_lb
  refine h_lb.trans (add_le_add ?_ (notDoneMass_run_succ_le_qMass B O hN))
  exact le_iSup (fun M => B.run O M (.inl o)) (N + 1)

lemma outputLaw_tsum_le_one {Dom Out σ : Type} (B : SQAlg Dom Out σ) (O : List σ → ℝ) :
    ∑' o : Out, B.outputLaw O o ≤ 1 := by
  have hmono : ∀ o : Out, Monotone (fun N => B.run O N (.inl o)) := by
    intro o
    refine monotone_nat_of_le_succ fun N => ?_
    calc B.run O N (.inl o)
        = B.run O N (.inl o) * B.next O (.inl o) (.inl o) := by simp [SQAlg.next]
      _ ≤ ∑' c, B.run O N c * B.next O c (.inl o) :=
          ENNReal.le_tsum (f := fun c => B.run O N c * B.next O c (.inl o)) (.inl o)
      _ = B.run O (N + 1) (.inl o) := by simp [SQAlg.run, PMF.bind_apply]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  unfold SQAlg.outputLaw
  rw [ENNReal.finsetSum_iSup_of_monotone hmono]
  refine iSup_le fun N => ?_
  calc ∑ o ∈ F, B.run O N (.inl o)
      ≤ ∑' o : Out, B.run O N (.inl o) := ENNReal.sum_le_tsum F
    _ ≤ ∑' c : Out ⊕ List σ, B.run O N c :=
        ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective (B.run O N)
    _ = 1 := PMF.tsum_coe (B.run O N)

/-! ### Part 6: Bernoulli Inequality and Statistical Difference Bound -/

lemma bernoulli_sub : ∀ (m : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0, _, _, _ => by simp
  | m + 1, x, hx0, hx1 => by
    have ih := bernoulli_sub m x hx0 hx1
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hmx2 : 0 ≤ (m : ℝ) * (x * x) := by positivity
    rw [pow_succ]
    push_cast
    linarith

lemma statDiff_le_of_pointwise_ge {Out : Type*} (μ ν : Out → ENNReal) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hμ : ∑' o, μ o ≤ 1) (hν : ∑' o, ν o = 1)
    (hge : ∀ o, ENNReal.ofReal (1 - β) * ν o ≤ μ o) :
    statDiff μ ν ≤ ENNReal.ofReal β := by
  classical
  unfold statDiff
  refine iSup_le fun S => ?_
  set A_S := ∑' o, S.indicator μ o
  set A_Sc := ∑' o, Sᶜ.indicator μ o
  set B_S := ∑' o, S.indicator ν o
  set B_Sc := ∑' o, Sᶜ.indicator ν o
  have h_ind_compl : ∀ (f : Out → ENNReal) (o : Out), S.indicator f o + Sᶜ.indicator f o = f o := by
    intro f o; by_cases ho : o ∈ S <;> simp [ho]
  have hA_split : A_S + A_Sc = ∑' o, μ o := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr (h_ind_compl μ)
  have hB_split : B_S + B_Sc = 1 := by
    rw [← ENNReal.tsum_add, tsum_congr (h_ind_compl ν), hν]
  have hA_le : A_S + A_Sc ≤ 1 := hA_split ▸ hμ
  have hB_S_le : B_S ≤ 1 := (le_self_add : B_S ≤ B_S + B_Sc).trans hB_split.le
  have hB_Sc_le : B_Sc ≤ 1 := (le_add_self : B_Sc ≤ B_S + B_Sc).trans hB_split.le
  have h1mβ : ENNReal.ofReal (1 - β) + ENNReal.ofReal β = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hβ1) hβ0, sub_add_cancel, ENNReal.ofReal_one]
  have hge_S : ENNReal.ofReal (1 - β) * B_S ≤ A_S := by
    dsimp [B_S, A_S]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun o => ?_
    by_cases ho : o ∈ S <;> simp [ho, hge o]
  have hge_Sc : ENNReal.ofReal (1 - β) * B_Sc ≤ A_Sc := by
    dsimp [B_Sc, A_Sc]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun o => ?_
    by_cases ho : o ∈ S <;> simp [ho, hge o]
  have h_BS_le : B_S ≤ A_S + ENNReal.ofReal β := by
    calc B_S = 1 * B_S := (one_mul B_S).symm
      _ = (ENNReal.ofReal (1 - β) + ENNReal.ofReal β) * B_S := by rw [h1mβ]
      _ = ENNReal.ofReal (1 - β) * B_S + ENNReal.ofReal β * B_S := add_mul _ _ _
      _ ≤ A_S + ENNReal.ofReal β * 1 :=
          add_le_add hge_S (mul_le_mul_of_nonneg_left hB_S_le zero_le)
      _ = A_S + ENNReal.ofReal β := by rw [mul_one]
  have h_AS_le : A_S ≤ B_S + ENNReal.ofReal β := by
    have h1 : A_S + ENNReal.ofReal (1 - β) * B_Sc ≤ B_S + B_Sc := by
      calc A_S + ENNReal.ofReal (1 - β) * B_Sc
          ≤ A_S + A_Sc := add_le_add le_rfl hge_Sc
        _ ≤ 1 := hA_le
        _ = B_S + B_Sc := hB_split.symm
    have h2 : B_S + B_Sc ≤ B_S + ENNReal.ofReal β + ENNReal.ofReal (1 - β) * B_Sc := by
      calc B_S + B_Sc = B_S + 1 * B_Sc := by rw [one_mul]
        _ = B_S + (ENNReal.ofReal β + ENNReal.ofReal (1 - β)) * B_Sc := by
            rw [add_comm (ENNReal.ofReal β), h1mβ]
        _ = B_S + ENNReal.ofReal β * B_Sc + ENNReal.ofReal (1 - β) * B_Sc := by
            rw [add_mul, add_assoc]
        _ ≤ B_S + ENNReal.ofReal β * 1 + ENNReal.ofReal (1 - β) * B_Sc :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB_Sc_le zero_le)) le_rfl
        _ = B_S + ENNReal.ofReal β + ENNReal.ofReal (1 - β) * B_Sc := by rw [mul_one]
    have hfin : ENNReal.ofReal (1 - β) * B_Sc ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_of_lt (lt_of_le_of_lt hB_Sc_le ENNReal.one_lt_top))
    exact (ENNReal.add_le_add_iff_right hfin).mp (h1.trans h2)
  rcases le_total A_S B_S with hle | hle
  · rw [tsub_eq_zero_of_le hle, zero_add]
    exact tsub_le_iff_left.mpr h_BS_le
  · rw [tsub_eq_zero_of_le hle, add_zero]
    exact tsub_le_iff_left.mpr h_AS_le

end AdaptiveSQ

namespace AdaptiveSQ

-- Real form of the privacy comparison from Claim 5.9
lemma loc_real {Dom W : Type*} (R : Dom → PMF W) (e : ℝ) (h : IsLocalRandomizerPMF R e)
    (u u' : Dom) (w : W) : (R u w).toReal ≤ Real.exp e * (R u' w).toReal := by
  have h1 := h u u' w
  have hne : ENNReal.ofReal (Real.exp e) * R u' w ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)
  have := ENNReal.toReal_mono hne h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos e).le] at this

variable {D V : Type} [MeasurableSpace D]

noncomputable def cap (r : D → ENNReal) : ℝ :=
  sSup (Set.range fun u => (r u).toReal)

structure Likelihood (r : D → ENNReal) (a : ℝ) : Prop where
  meas : Measurable r
  one : ∀ u, r u ≤ 1
  pos : ∀ u, 0 < r u
  compare : ∀ u u', (r u).toReal ≤ Real.exp a * (r u').toReal

variable {a e ε : ℝ} {r : D → ENNReal} {R : D → PMF V}

lemma Likelihood.fin (hr : Likelihood r a) (u : D) : r u ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (hr.one u) ENNReal.one_lt_top)

lemma Likelihood.cap_le (hr : Likelihood r a) (u : D) :
    cap r ≤ Real.exp a * (r u).toReal := by
  refine csSup_le ⟨_, ⟨u,rfl⟩⟩ ?_
  rintro _ ⟨v,rfl⟩
  exact hr.compare v u

lemma Likelihood.le_cap (hr : Likelihood r a) (u : D) :
    (r u).toReal ≤ cap r := by
  refine le_csSup ⟨1, ?_⟩ ⟨u,rfl⟩
  rintro _ ⟨v,rfl⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hr.one v)

lemma Likelihood.cap_pos (hr : Likelihood r a) (u₀ : D) : 0 < cap r :=
  (ENNReal.toReal_pos (hr.pos u₀).ne' (hr.fin u₀)).trans_le (hr.le_cap u₀)

noncomputable def proposal (r : D → ENNReal) (R : D → PMF V) (e : ℝ) (u₀ : D) : Stage D V where
  q := R u₀
  g v u := (r u).toReal * (R u v).toReal / (cap r * Real.exp e * (R u₀ v).toReal)

lemma proposal_meas (hr : Likelihood r a) (hm : ∀ v, Measurable fun u => R u v)
    (e : ℝ) (u₀ : D) (v : V) : Measurable ((proposal r R e u₀).g v) :=
  (hr.meas.ennreal_toReal.mul (hm v).ennreal_toReal).div_const _

lemma proposal_bounds (hr : Likelihood r a) (hR : IsLocalRandomizerPMF R e)
    (he : e ≤ ε) (hae : a + e ≤ ε)
    (u₀ : D) (v : V) (hv : 0 < R u₀ v) (u : D) :
    (proposal r R e u₀).g v u ∈ Set.Icc (Real.exp (-(2*ε))) 1 := by
  have hcap := hr.cap_pos u₀
  have hv0 := ENNReal.toReal_pos hv.ne' (PMF.apply_ne_top _ _)
  have hd : 0 < cap r * Real.exp e * (R u₀ v).toReal := by positivity
  change Real.exp (-(2*ε)) ≤ _ / _ ∧ _ / _ ≤ (1 : ℝ)
  constructor
  · rw [le_div_iff₀ hd, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc cap r * Real.exp e * (R u₀ v).toReal
        ≤ Real.exp a * (r u).toReal * Real.exp e * (Real.exp e * (R u v).toReal) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hr.cap_le u) (Real.exp_pos _).le)
            (loc_real R e hR u₀ u v) hv0.le (by positivity)
      _ = Real.exp (a + e + e) * ((r u).toReal * (R u v).toReal) := by
        rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · rw [div_le_one hd, mul_assoc]
    exact mul_le_mul (hr.le_cap u) (loc_real R e hR u u₀ v)
      ENNReal.toReal_nonneg hcap.le

lemma proposal_legal (hr : Likelihood r a) (hm : ∀ v, Measurable fun u => R u v)
    (hR : IsLocalRandomizerPMF R e) (he : e ≤ ε) (hae : a + e ≤ ε)
    (u₀ : D) (v : V) (hv : 0 < R u₀ v) :
    Measurable ((proposal r R e u₀).g v) ∧ ∀ u, |(proposal r R e u₀).g v u| ≤ 1 := by
  refine ⟨proposal_meas hr hm e u₀ v, fun u => ?_⟩
  obtain ⟨hl,hu⟩ := proposal_bounds hr hR he hae u₀ v hv u
  rw [abs_of_nonneg ((Real.exp_pos _).le.trans hl)]
  exact hu

variable (P : Measure D) [IsProbabilityMeasure P]

noncomputable def posterior (P : Measure D) (r : D → ENNReal) (R : D → PMF V)
    (v : V) : ENNReal :=
  (∫⁻ u, r u * R u v ∂P) / (∫⁻ u, r u ∂P)

lemma Likelihood.avg_fin (hr : Likelihood r a) : (∫⁻ u, r u ∂P) ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
  calc (∫⁻ u, r u ∂P) ≤ ∫⁻ _ : D, (1 : ENNReal) ∂P := lintegral_mono hr.one
    _ = 1 := by simp

lemma Likelihood.avg_pos (hr : Likelihood r a) : (∫⁻ u, r u ∂P) ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff hr.meas]
  intro h
  obtain ⟨u, hu⟩ := h.exists
  exact (hr.pos u).ne' hu

lemma Likelihood.avg_bound (hr : Likelihood r a) :
    cap r ≤ Real.exp a * (∫⁻ u, r u ∂P).toReal := by
  have hint : Integrable (fun u => (r u).toReal) P := by
    apply Integrable.of_bound hr.meas.ennreal_toReal.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hr.one u)
  have h := integral_mono (integrable_const (cap r)) (hint.const_mul (Real.exp a)) hr.cap_le
  rw [integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_toReal hr.meas.aemeasurable
      (Filter.Eventually.of_forall fun u => lt_top_iff_ne_top.mpr (hr.fin u))] at h
  exact h

lemma posterior_sum (hr : Likelihood r a) (hm : ∀ v, Measurable fun u => R u v)
    (hR : IsLocalRandomizerPMF R e) (u₀ : D) : ∑' v, posterior P r R v = 1 := by
  unfold posterior
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  have hsum : ∑' v, (∫⁻ u, r u * R u v ∂P) = ∫⁻ u, r u ∂P := by
    let S := (R u₀).support
    have : Countable S := (R u₀).support_countable.to_subtype
    have hzero : ∀ u v, v ∉ S → R u v = 0 := by
      intro u v hv
      have hz : R u₀ v = 0 := by simpa [S, PMF.mem_support_iff] using hv
      exact le_antisymm ((hR u u₀ v).trans (by simp [hz])) bot_le
    have hsupp : Function.support (fun v => ∫⁻ u, r u * R u v ∂P) ⊆ S := by
      intro v hv
      by_contra h
      apply hv
      simp [fun u => hzero u v h]
    rw [← tsum_subtype_eq_of_support_subset hsupp,
      ← lintegral_tsum (f := fun (v : S) u => r u * R u v.1) (fun v : S => (hr.meas.mul (hm v.1)).aemeasurable)]
    refine lintegral_congr fun u => ?_
    have hh : Function.support (fun v => R u v) ⊆ S := by
      intro v hv
      by_contra h
      exact hv (hzero u v h)
    rw [ENNReal.tsum_mul_left, tsum_subtype_eq_of_support_subset hh, PMF.tsum_coe, mul_one]
  rw [hsum, ENNReal.mul_inv_cancel (hr.avg_pos P) (hr.avg_fin P)]

lemma posterior_iter (hr : Likelihood r a) (hm : ∀ v, Measurable fun u => R u v)
    (hR : IsLocalRandomizerPMF R e) (he : e ≤ ε) (hae : a + e ≤ ε) (u₀ : D) :
    ∃ s : ℝ, Real.exp (-ε) ≤ s ∧
      (∀ v, ((proposal r R e u₀).q v).toReal * (∫ u, (proposal r R e u₀).g v u ∂P)
        = s * (posterior P r R v).toReal) ∧
      ∀ v, 0 < (proposal r R e u₀).q v →
        (∫ u, (proposal r R e u₀).g v u ∂P) ∈ Set.Icc (Real.exp (-(2 * ε))) 1 := by
  have hcap := hr.cap_pos u₀
  have havg := ENNReal.toReal_pos (hr.avg_pos P) (hr.avg_fin P)
  refine ⟨(∫⁻ u, r u ∂P).toReal / (cap r * Real.exp e), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc cap r * Real.exp e ≤ (Real.exp a * (∫⁻ u, r u ∂P).toReal) * Real.exp e :=
          mul_le_mul_of_nonneg_right (hr.avg_bound P) (Real.exp_pos _).le
      _ = Real.exp (a+e) * (∫⁻ u, r u ∂P).toReal := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hae) havg.le
  · intro v
    by_cases hv : 0 < R u₀ v
    · have hv0 := ENNReal.toReal_pos hv.ne' (PMF.apply_ne_top _ _)
      have hrw : (∫ u, (r u).toReal * (R u v).toReal ∂P) =
          (∫⁻ u, r u * R u v ∂P).toReal := by
        simp_rw [← ENNReal.toReal_mul]
        exact integral_toReal (hr.meas.mul (hm v)).aemeasurable
          (Filter.Eventually.of_forall fun u => lt_top_iff_ne_top.mpr
            (ENNReal.mul_ne_top (hr.fin u) (PMF.apply_ne_top _ _)))
      simp only [proposal, posterior, integral_div, hrw, ENNReal.toReal_div]
      field_simp
    · have hz : R u₀ v = 0 := le_antisymm (not_lt.mp hv) bot_le
      have h0 : ∀ u, R u v = 0 := fun u =>
        le_antisymm ((hR u u₀ v).trans (by simp [hz])) bot_le
      simp [proposal, posterior, h0]
  · intro v hv
    have h := proposal_bounds hr hR he hae u₀ v hv
    have hint : Integrable ((proposal r R e u₀).g v) P :=
      Integrable.of_bound (proposal_meas hr hm e u₀ v).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]; exact (proposal_legal hr hm hR he hae u₀ v hv).2 u)
    constructor
    · simpa using integral_mono (integrable_const (Real.exp (-(2*ε)))) hint (fun u => (h u).1)
    · simpa using integral_mono hint (integrable_const (1 : ℝ)) (fun u => (h u).2)

end AdaptiveSQ

namespace AdaptiveSQ

-- Nonnegativity of each privacy charge, following shivm, Prove2Me
-- 9da7fd47-eba1-49fe-82a3-a54c173a2dd7 (Apache-2.0).
lemma eps_nonneg {Dom W : Type*} (R : Dom → PMF W) (e : ℝ) (h : IsLocalRandomizerPMF R e)
    (u : Dom) : 0 ≤ e := by
  obtain ⟨w, hw⟩ := (R u).support_nonempty
  have hpos : 0 < (R u w).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hw) (PMF.apply_ne_top _ _)
  have := loc_real R e h u u w
  have h1 : 1 ≤ Real.exp e := by
    by_contra hc; push Not at hc; nlinarith
  by_contra hc; push Not at hc
  have := Real.exp_lt_one_iff.mpr hc
  linarith

variable {D V Out : Type} [MeasurableSpace D] {n t : ℕ} {ε : ℝ}
variable (A : LocalAlg D V Out n t ε) (b : Fin t → V)

abbrev row (j : Fin t) := A.idx j (histPrefix b j)
abbrev call (j : Fin t) := A.R j (histPrefix b j)
abbrev charge (j : Fin t) := A.eps j (histPrefix b j)

def visits (k : ℕ) (i : Fin n) : Finset (Fin t) :=
  Finset.univ.filter fun j => j.val < k ∧ row A b j = i

noncomputable def weight (k : ℕ) (i : Fin n) (u : D) : ENNReal :=
  ∏ j ∈ visits A b k i, call A b j u (b j)

noncomputable def spent (j : Fin t) : ℝ :=
  ∑ l ∈ visits A b j.val (row A b j), charge A b l

noncomputable abbrev beforeWeight (j : Fin t) := weight A b j.val (row A b j)

lemma weight_meas (k : ℕ) (i : Fin n) : Measurable (weight A b k i) :=
  Finset.measurable_prod _ fun j _ => A.measurable_R j (histPrefix b j) (b j)

lemma weight_le_one (k : ℕ) (i : Fin n) (u : D) : weight A b k i u ≤ 1 := by
  apply Finset.prod_le_one' (fun j _ => PMF.coe_le_one _ _)

lemma weight_compare (j : Fin t) (u v : D) :
    (beforeWeight A b j u).toReal ≤ Real.exp (spent A b j) * (beforeWeight A b j v).toReal := by
  unfold beforeWeight weight spent
  rw [ENNReal.toReal_prod, ENNReal.toReal_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun l _ => ENNReal.toReal_nonneg)
    (fun l _ => loc_real _ _ (A.isLocal l (histPrefix b l)) u v (b l))

lemma charge_bound (u₀ : D) (j : Fin t) :
    0 ≤ spent A b j ∧ charge A b j ≤ ε ∧ spent A b j + charge A b j ≤ ε := by
  have hn : ∀ l, 0 ≤ charge A b l := fun l => eps_nonneg _ _ (A.isLocal l _) u₀
  have hn' : 0 ≤ spent A b j := Finset.sum_nonneg (fun l _ => hn l)
  have hsum : spent A b j + charge A b j ≤ ε := by
    unfold spent
    rw [add_comm, ← Finset.sum_insert (by simp [visits] :
      j ∉ visits A b j.val (row A b j))]
    refine le_trans ?_ (A.budget b (row A b j))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => hn l)
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.2⟩
  exact ⟨hn', by linarith, hsum⟩

-- On impossible histories the simulator can use any legal stage.
noncomputable def clean (r : D → ENNReal) : D → ENNReal := by
  classical
  exact if ∀ u, 0 < r u then r else fun _ => 1

lemma live (j : Fin t) (h : ∀ u, 0 < beforeWeight A b j u) :
    Likelihood (beforeWeight A b j) (spent A b j) :=
  ⟨weight_meas _ _ _ _, weight_le_one _ _ _ _, h, weight_compare A b j⟩

lemma clean_ok (u₀ : D) (j : Fin t) :
    Likelihood (clean (beforeWeight A b j)) (spent A b j) := by
  classical
  unfold clean
  split
  · exact live A b j ‹_›
  · refine ⟨measurable_const, fun _ => le_rfl, fun _ => one_pos, fun _ _ => ?_⟩
    simpa using Real.one_le_exp (charge_bound A b u₀ j).1

noncomputable def makePlan (u₀ : D) : Plan D V t :=
  fun j c => proposal (clean (beforeWeight A c j)) (call A c j) (charge A c j) u₀

noncomputable def makeKernel (P : Measure D) : Kernel V t :=
  fun c j => posterior P (clean (beforeWeight A c j)) (call A c j)

lemma plan_legal (u₀ : D) : Legal (makePlan A u₀) := by
  intro j c v hv
  obtain ⟨_,he,hae⟩ := charge_bound A c u₀ j
  exact proposal_legal (clean_ok A c u₀ j) (A.measurable_R j (histPrefix c j))
    (A.isLocal j _) he hae u₀ v hv

lemma kernel_prefix (P : Measure D) : Prefix (makeKernel A P) := by
  intro j c d heq
  have hpre : ∀ l : Fin t, l.val ≤ j.val → histPrefix c l = histPrefix d l := by
    intro l hl
    funext m
    exact (heq ⟨m, m.isLt.trans l.isLt⟩ (m.isLt.trans_le hl)).symm
  have hrow : row A c j = row A d j := by unfold row; rw [hpre j le_rfl]
  have hcall : call A c j = call A d j := by unfold call; rw [hpre j le_rfl]
  have hvisit : visits A c j.val (row A c j) = visits A d j.val (row A d j) := by
    ext l
    simp only [visits, Finset.mem_filter, Finset.mem_univ, true_and, hrow]
    by_cases h : l.val < j.val
    · simp [row, hpre l h.le]
    · simp [h]
  have hw : beforeWeight A c j = beforeWeight A d j := by
    funext u
    unfold beforeWeight weight
    refine Finset.prod_congr hvisit ?_
    intro l hl
    have h := (Finset.mem_filter.mp hl).2.1
    unfold call
    rw [hpre l h.le, heq l h]
  unfold makeKernel
  rw [hw, hcall]

lemma plan_valid (u₀ : D) (P : Measure D) [IsProbabilityMeasure P] :
    Valid (makePlan A u₀) P ε (makeKernel A P) := by
  refine ⟨kernel_prefix A P, ?_, ?_⟩
  · intro j c
    exact posterior_sum P (clean_ok A c u₀ j) (A.measurable_R j (histPrefix c j))
      (A.isLocal j _) u₀
  · intro j c
    obtain ⟨_,he,hae⟩ := charge_bound A c u₀ j
    exact posterior_iter P (clean_ok A c u₀ j) (A.measurable_R j (histPrefix c j))
      (A.isLocal j _) he hae u₀

lemma posterior_cancel (P : Measure D) [IsProbabilityMeasure P] (j : Fin t) :
    (∫⁻ u, beforeWeight A b j u ∂P) * makeKernel A P b j (b j) =
      ∫⁻ u, beforeWeight A b j u * call A b j u (b j) ∂P := by
  classical
  by_cases h : ∀ u, 0 < beforeWeight A b j u
  · have hr := live A b j h
    unfold makeKernel clean posterior
    rw [if_pos h, ENNReal.mul_div_cancel (hr.avg_pos P) (hr.avg_fin P)]
  · push Not at h
    obtain ⟨v,hv⟩ := h
    have hz : ∀ u, beforeWeight A b j u = 0 := by
      intro u
      have hu := weight_compare A b j u v
      rw [le_zero_iff.mp hv, ENNReal.toReal_zero, mul_zero] at hu
      exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hu ENNReal.toReal_nonneg) |>.resolve_right
        (ne_of_lt ((weight_le_one A b j.val (row A b j) u).trans_lt ENNReal.one_lt_top))
    simp [hz]

lemma weight_succ_eq (j : Fin t) (u : D) :
    weight A b (j.val+1) (row A b j) u = beforeWeight A b j u * call A b j u (b j) := by
  have h : visits A b (j.val+1) (row A b j) = insert j (visits A b j.val (row A b j)) := by
    ext l
    simp only [visits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases he : l = j
    · subst l; simp
    · have hne : l.val ≠ j.val := fun hh => he (Fin.ext hh)
      rw [or_iff_right he, show l.val < j.val + 1 ↔ l.val < j.val by omega]
  unfold beforeWeight weight
  rw [h, Finset.prod_insert (by simp [visits]), mul_comm]

lemma weight_succ_ne (j : Fin t) (i : Fin n) (hi : i ≠ row A b j) :
    weight A b (j.val+1) i = weight A b j.val i := by
  have h : visits A b (j.val+1) i = visits A b j.val i := by
    ext l
    simp only [visits, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases he : l = j
    · subst l; simp [Ne.symm hi]
    · have hne : l.val ≠ j.val := fun hh => he (Fin.ext hh)
      rw [show l.val < j.val + 1 ↔ l.val < j.val by omega]
  unfold weight
  rw [h]

end AdaptiveSQ

namespace AdaptiveSQ

lemma lintegral_pi_prod_fn {Dom : Type*} [MeasurableSpace Dom] (μ : Measure Dom)
    [IsProbabilityMeasure μ] :
    ∀ {n : ℕ} (g : Fin n → Dom → ENNReal), (∀ i, Measurable (g i)) →
      (∫⁻ z : Fin n → Dom, (∏ i : Fin n, g i (z i)) ∂(Measure.pi fun _ : Fin n => μ)) =
        ∏ i : Fin n, ∫⁻ x : Dom, g i x ∂μ
  | 0, _, _ => by simp
  | m + 1, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Dom) 0
    have hmp : (μ.prod (Measure.pi fun _ : Fin m => μ)).map e.symm =
        Measure.pi (fun _ : Fin (m + 1) => μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm.map_eq
    have hm_prod : Measurable (fun z : Fin (m + 1) → Dom => ∏ i : Fin (m + 1), g i (z i)) :=
      Finset.measurable_prod Finset.univ fun i _ => (hg i).comp (measurable_pi_apply i)
    rw [← hmp, lintegral_map hm_prod e.symm.measurable]
    have h_split : (fun p : Dom × (Fin m → Dom) => ∏ i : Fin (m + 1), g i (e.symm p i)) =
        fun p : Dom × (Fin m → Dom) => g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      ext ⟨x, y⟩
      have he : e.symm (x, y) = (0 : Fin (m + 1)).insertNth x y := rfl
      rw [he, Fin.prod_univ_succAbove _ 0, Fin.insertNth_apply_same]
      simp
    rw [h_split]
    have hm_prod_m : Measurable (fun y : Fin m → Dom => ∏ j : Fin m, g j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hg 0).aemeasurable hm_prod_m.aemeasurable,
      lintegral_pi_prod_fn μ (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

variable {D V Out : Type} [MeasurableSpace D] {n t : ℕ} {ε : ℝ}
variable (A : LocalAlg D V Out n t ε) (b : Fin t → V) (P : Measure D) [IsProbabilityMeasure P]

lemma prefix_law (k : ℕ) (hk : k ≤ t) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < k), makeKernel A P b j (b j)) =
      ∏ i : Fin n, ∫⁻ u, weight A b k i u ∂P := by
  induction k with
  | zero =>
    simp [weight, visits]
  | succ k ih =>
    let j : Fin t := ⟨k,hk⟩
    let i := row A b j
    have hfilter : Finset.univ.filter (fun l : Fin t => l.val < k + 1) =
        insert j (Finset.univ.filter (fun l : Fin t => l.val < k)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      have he : l = j ↔ l.val = k := Fin.ext_iff
      rw [he]
      omega
    have herase : (∏ m ∈ Finset.univ.erase i, ∫⁻ u, weight A b (k+1) m u ∂P) =
        ∏ m ∈ Finset.univ.erase i, ∫⁻ u, weight A b k m u ∂P := by
      refine Finset.prod_congr rfl ?_
      intro m hm
      exact congrArg (fun r : D → ENNReal => ∫⁻ u, r u ∂P)
        (weight_succ_ne A b j m (Finset.ne_of_mem_erase hm))
    rw [hfilter, Finset.prod_insert (by simp [j]), ih (by omega),
      ← Finset.mul_prod_erase Finset.univ (fun m => ∫⁻ u, weight A b k m u ∂P) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun m => ∫⁻ u, weight A b (k+1) m u ∂P) (Finset.mem_univ i),
      herase, ← mul_assoc, mul_comm (makeKernel A P b j (b j))]
    congr 1
    exact (posterior_cancel A b P j).trans (lintegral_congr (fun u => (weight_succ_eq A b j u).symm))

lemma transcript_law :
    (∏ j : Fin t, makeKernel A P b j (b j)) =
      ∫⁻ z, A.transcriptMass z b ∂(Measure.pi fun _ : Fin n => P) := by
  have h := prefix_law A b P t le_rfl
  have hall : Finset.univ.filter (fun j : Fin t => j.val < t) = Finset.univ :=
    Finset.filter_true_of_mem (fun j _ => j.isLt)
  rw [hall] at h
  rw [h, ← lintegral_pi_prod_fn P (weight A b t) (weight_meas A b t)]
  refine lintegral_congr fun z => ?_
  unfold LocalAlg.transcriptMass
  change (∏ i, weight A b t i (z i)) = ∏ j, call A b j (z (row A b j)) (b j)
  rw [← Finset.prod_fiberwise_of_maps_to (g := row A b) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold weight visits
  refine Finset.prod_congr ?_ ?_
  · ext j; simp
  · intro j hj
    rw [(Finset.mem_filter.mp hj).2]

lemma iid_formula (c : Fin t → V) (o : Out) :
    targetMass (makeKernel A P) A.out 0 c o = A.iidOutputLaw P o := by
  classical
  unfold targetMass LocalAlg.iidOutputLaw
  refine tsum_congr fun d => ?_
  have h := transcript_law A d P
  by_cases ho : A.out d = o <;> simp [ho,h]

end AdaptiveSQ

open AdaptiveSQ

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Dom W Out : Type) [MeasurableSpace Dom] (n t : ℕ) (ε β : ℝ) (u₀ : Dom),
        0 < ε → 0 < β → β ≤ 1 → 1 ≤ t →
        ∀ A : LocalAlg Dom W Out n t ε,
          ∃ (σ : Type) (B : SQAlg Dom Out σ),
            B.AsksOnly (simTolerance ε β t) ∧
            ∀ (P : Measure Dom) [IsProbabilityMeasure P] (O : List σ → ℝ),
              B.IsValidOracle P O →
                B.expectedQueries O ≤ ENNReal.ofReal (C * t * Real.exp ε) ∧
                statDiff (B.outputLaw O) (A.iidOutputLaw P) ≤ ENNReal.ofReal β := by
  refine ⟨2, by norm_num, ?_⟩
  intro Dom W Out _ n t ε β u₀ hε hβ hβ1 ht A
  obtain ⟨v₀, _⟩ := (A.R ⟨0, ht⟩ Fin.elim0 u₀).support_nonempty
  let M := makePlan A u₀
  let B := simAlg u₀ ε β v₀ M A.out
  refine ⟨SimState Out W t, B, simAlg_asksOnly u₀ ε β v₀ M A.out (plan_legal A u₀), ?_⟩
  intro P _ O hO
  let T := makeKernel A P
  have ok : Valid M P ε T := plan_valid A u₀ P
  refine ⟨expectedQueries_simAlg_le u₀ ε β v₀ M A.out P hε hβ hβ1 ht T ok O hO, ?_⟩
  have h_iid_sum : ∑' o : Out, A.iidOutputLaw P o = 1 := by
    simp_rw [← iid_formula A P (fun _ => v₀)]
    exact targetMass_tsum u₀ ε M A.out P T ok 0 (fun _ => v₀)
  refine statDiff_le_of_pointwise_ge _ _ β hβ.le hβ1
    (outputLaw_tsum_le_one B O) h_iid_sum (fun o => ?_)
  rw [← iid_formula A P (fun _ => v₀) o]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    (outputLaw_simAlg_ge u₀ ε β v₀ M A.out P hε hβ hβ1 ht T ok O hO o)
  apply ENNReal.ofReal_le_ofReal
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have h3φ : 3 * simPhi β t = β / t := by
    unfold simPhi; field_simp
  rw [h3φ]
  have hβt0 : 0 ≤ β / t := by positivity
  have hβt1 : β / t ≤ 1 := by
    rw [div_le_one ht_pos]
    exact hβ1.trans (by exact_mod_cast ht)
  have hbern := bernoulli_sub t (β / t) hβt0 hβt1
  have hmul : (t : ℝ) * (β / t) = β := mul_div_cancel₀ β ht_pos.ne'
  linarith
