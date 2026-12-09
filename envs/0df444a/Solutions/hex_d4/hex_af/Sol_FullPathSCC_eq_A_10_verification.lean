-- Prove2me | solution 1 for FullPathSCC.eq_A_10_verification
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:28:20.056203+00:00
-- url     : https://prove2.me/submissions/4851fe17-17bc-4be4-a489-25bbb41d459d

import Mathlib
import Definitions.hex_72.hex_ea.Def_FullPathSCC_Model
import Definitions.hex_0d.hex_62.Def_FullPathSCC_Model_obj
import Definitions.hex_b0.hex_54.Def_FullPathSCC_Model_fullPathUtility
import Theorems.hex_15.hex_0b.Thm_FullPathSCC_full_path_recursion_model
import Theorems.hex_a5.hex_57.Thm_FullPathSCC_ln_monotone_certainty_equivalent

open FullPathSCC Model

private lemma inBox_next_m5 {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} (ht : t < M.N) {x : State S} (hx : M.InBox x) {a : ℝ × ℝ}
    (ha : AdmissibleAction x a) (j : S) : M.InBox (M.next t x a j) :=
  ⟨hM.gK_mem t ht x.1 x.2.1 x.2.2 a.1 a.2 hx.1 hx.2 ha.1 ha.2,
   hM.gT_mem t ht x.1 x.2.1 a.2 hx.1 hx.2 ha.2⟩

private lemma trajectory_cons_m5 {S : Type*} (M : Model S) (t : ℕ) (x : State S) (π : Plan S)
    (j : S) :
    ∀ (n : ℕ) (ω : Fin n → S),
      M.trajectory t x π (n + 1) (Fin.cons j ω) =
        M.trajectory (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) n ω := by
  intro n
  induction n with
  | zero =>
    intro ω
    have hinit : Fin.init (Fin.cons (α := fun _ => S) j ω) = Fin.elim0 := Subsingleton.elim _ _
    simp [trajectory, hinit]
  | succ n ih =>
    intro ω
    have hinit : Fin.init (Fin.cons (α := fun _ => S) j ω) = Fin.cons j (Fin.init ω) := by
      ext i; cases i using Fin.cases <;> simp [Fin.init]
    have hlast : (Fin.cons (α := fun _ => S) j ω) (Fin.last (n + 1)) = ω (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have htime : t + (n + 1) = (t + 1) + n := by omega
    conv_lhs => unfold trajectory
    rw [hinit, hlast, ih (Fin.init ω), htime]
    rfl

private lemma planAdmissible_shift_m5 {S : Type*} (M : Model S) {t : ℕ} (ht : t < M.N)
    {x : State S} {π : Plan S} (hπ : M.PlanAdmissible t x π) (j : S) :
    M.PlanAdmissible (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) := by
  intro n hn ω
  have h := hπ (n + 1) (by omega) (Fin.cons j ω)
  rwa [trajectory_cons_m5] at h

private lemma markovTrajectory_cons {S : Type*} (M : Model S) (t : ℕ) (x : State S)
    (φ : ℕ → State S → ℝ × ℝ) (j : S) :
    ∀ (n : ℕ) (ω : Fin n → S),
      M.markovTrajectory t x φ (n + 1) (Fin.cons j ω) =
        M.markovTrajectory (t + 1) (M.next t x (φ t x) j) φ n ω := by
  intro n
  induction n with
  | zero =>
    intro ω
    simp [markovTrajectory]
  | succ n ih =>
    intro ω
    have hinit : Fin.init (Fin.cons (α := fun _ => S) j ω) = Fin.cons j (Fin.init ω) := by
      ext i; cases i using Fin.cases <;> simp [Fin.init]
    have hlast : (Fin.cons (α := fun _ => S) j ω) (Fin.last (n + 1)) = ω (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have htime : t + (n + 1) = (t + 1) + n := by omega
    conv_lhs => unfold markovTrajectory
    rw [hinit, hlast, ih (Fin.init ω), htime]
    rfl

private lemma shiftPlan_markovPlan {S : Type*} (M : Model S) (t : ℕ) (x : State S)
    (φ : ℕ → State S → ℝ × ℝ) (j : S) :
    shiftPlan (M.markovPlan t x φ) j = M.markovPlan (t + 1) (M.next t x (φ t x) j) φ := by
  funext n ω
  unfold shiftPlan markovPlan
  have htime : t + (n + 1) = (t + 1) + n := by omega
  rw [htime, markovTrajectory_cons]

private lemma trajectory_markovPlan {S : Type*} (M : Model S) (t : ℕ) (x : State S)
    (φ : ℕ → State S → ℝ × ℝ) :
    ∀ (n : ℕ) (ω : Fin n → S),
      M.trajectory t x (M.markovPlan t x φ) n ω = M.markovTrajectory t x φ n ω := by
  intro n
  induction n with
  | zero =>
    intro _; rfl
  | succ n ih =>
    intro ω
    simp only [trajectory, markovTrajectory, markovPlan, ih (Fin.init ω)]

private lemma fullPathUtility_terminal {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    (x : State S) (π : Plan S) :
    M.fullPathUtility M.N x π = M.h x.1 x.2.1 x.2.2 := by
  have hkt_pos : 0 < M.kt M.N := mul_pos hM.k_pos (pow_pos hM.β_pos M.N)
  have hkt_ne : M.kt M.N ≠ 0 := hkt_pos.ne'
  unfold fullPathUtility
  letI : Unique (Fin (M.N - M.N) → S) :=
    ⟨⟨fun n => absurd n.isLt (by omega)⟩, fun ω => funext fun n => absurd n.isLt (by omega)⟩
  rw [Fintype.sum_unique]
  have hprob : M.pathProb M.N x π default = 1 := by
    unfold pathProb
    exact Finset.prod_eq_one (fun n _ => absurd n.isLt (by omega))
  have hutil : M.pathUtility M.N x π default = M.h x.1 x.2.1 x.2.2 := by
    unfold pathUtility
    have hsum0 : ∑ n : Fin (M.N - M.N),
        M.β ^ (n : ℕ) * M.U (M.N + n) (π n (pathPrefix default n n.isLt.le)).1 = 0 :=
      Finset.sum_eq_zero (fun n _ => absurd n.isLt (by omega))
    have htraj : M.trajectory M.N x π (M.N - M.N) default = x := by
      have hsub : M.N - M.N = 0 := Nat.sub_self M.N
      have hgen : ∀ (m : ℕ) (hm : m = 0) (ω : Fin m → S), M.trajectory M.N x π m ω = x := by
        intro m hm ω; subst hm; rfl
      exact hgen (M.N - M.N) hsub default
    rw [hsum0, zero_add, htraj, Nat.sub_self, pow_zero, one_mul]
  rw [hprob, hutil, one_mul, Real.log_exp]
  field_simp [hkt_ne]

theorem solution {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (M : Model S) (hM : M.Standing) (V : ℕ → State S → ℝ) (φ : ℕ → State S → ℝ × ℝ)
    (hterm : ∀ x : State S, M.InBox x → V M.N x = M.h x.1 x.2.1 x.2.2)
    (hbell : ∀ t < M.N, ∀ x : State S, M.InBox x →
      IsGreatest {r | ∃ a, AdmissibleAction x a ∧ r = M.obj t (V (t + 1)) x a} (V t x))
    (hφ : ∀ t < M.N, ∀ x : State S, M.InBox x →
      AdmissibleAction x (φ t x) ∧ M.obj t (V (t + 1)) x (φ t x) = V t x) :
    ∀ t ≤ M.N, ∀ x : State S, M.InBox x →
      M.PlanAdmissible t x (M.markovPlan t x φ) ∧
      M.fullPathUtility t x (M.markovPlan t x φ) = V t x ∧
      ∀ π : Plan S, M.PlanAdmissible t x π → M.fullPathUtility t x π ≤ V t x := by
  have hmain : ∀ (d : ℕ) (t : ℕ), M.N - t = d → t ≤ M.N →
      ∀ x : State S, M.InBox x →
        M.PlanAdmissible t x (M.markovPlan t x φ) ∧
        M.fullPathUtility t x (M.markovPlan t x φ) = V t x ∧
        ∀ π : Plan S, M.PlanAdmissible t x π → M.fullPathUtility t x π ≤ V t x := by
    intro d
    induction d with
    | zero =>
      intro t hd _ x hx
      have htN : t = M.N := by omega
      subst htN
      refine ⟨?_, ?_, ?_⟩
      · intro n hn
        omega
      · rw [fullPathUtility_terminal M hM x, hterm x hx]
      · intro π _
        rw [fullPathUtility_terminal M hM x, hterm x hx]
    | succ d ih =>
      intro t hd ht x hx
      have hlt : t < M.N := by omega
      have hd' : M.N - (t + 1) = d := by omega
      obtain ⟨hφ_adm, hφ_obj⟩ := hφ t hlt x hx
      have hadm_mk : M.PlanAdmissible t x (M.markovPlan t x φ) := by
        intro n hn ω
        cases n with
        | zero =>
          simpa [trajectory, markovPlan, markovTrajectory] using hφ_adm
        | succ n =>
          have hω : ω = Fin.cons (ω 0) (Fin.tail ω) := (Fin.cons_self_tail ω).symm
          rw [hω, trajectory_markovPlan, markovTrajectory_cons]
          have hbox' : M.InBox (M.next t x (φ t x) (ω 0)) :=
            inBox_next_m5 M hM hlt hx hφ_adm (ω 0)
          have hih := (ih (t + 1) hd' hlt (M.next t x (φ t x) (ω 0)) hbox').1 n (by omega)
            (Fin.tail ω)
          rw [trajectory_markovPlan] at hih
          have hact : M.markovPlan t x φ (n + 1) (Fin.cons (ω 0) (Fin.tail ω)) =
              M.markovPlan (t + 1) (M.next t x (φ t x) (ω 0)) φ n (Fin.tail ω) := by
            have := congrFun (congrFun (shiftPlan_markovPlan M t x φ (ω 0)) n) (Fin.tail ω)
            exact this
          rwa [hact]
      refine ⟨hadm_mk, ?_, ?_⟩
      · have hrec := FullPathSCC.full_path_recursion_model M hM t hlt x hx
          (M.markovPlan t x φ) hadm_mk
        have h0 : (M.markovPlan t x φ) 0 Fin.elim0 = φ t x := by
          simp [markovPlan, markovTrajectory]
        rw [hrec, h0]
        have hcont : ∀ j : S,
            M.fullPathUtility (t + 1) (M.next t x (φ t x) j)
              (shiftPlan (M.markovPlan t x φ) j) = V (t + 1) (M.next t x (φ t x) j) := by
          intro j
          rw [shiftPlan_markovPlan]
          exact (ih (t + 1) hd' hlt (M.next t x (φ t x) j)
            (inBox_next_m5 M hM hlt hx hφ_adm j)).2.1
        simp_rw [hcont]
        exact hφ_obj
      · intro π hπ
        have hrec := FullPathSCC.full_path_recursion_model M hM t hlt x hx π hπ
        have ha : AdmissibleAction x (π 0 Fin.elim0) := hπ 0 (by omega) Fin.elim0
        have hkt_pos : 0 < M.kt t := mul_pos hM.k_pos (pow_pos hM.β_pos t)
        have hle_j : ∀ j : S,
            M.fullPathUtility (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) ≤
              V (t + 1) (M.next t x (π 0 Fin.elim0) j) := by
          intro j
          exact (ih (t + 1) hd' hlt (M.next t x (π 0 Fin.elim0) j)
            (inBox_next_m5 M hM hlt hx ha j)).2.2 (shiftPlan π j)
            (planAdmissible_shift_m5 M hlt hπ j)
        have hmon := FullPathSCC.ln_monotone_certainty_equivalent (M.kt t) M.β hkt_pos
          hM.β_pos.le (fun j => M.p x.2.2 j x.2.1)
          (fun j => hM.p_nonneg x.2.2 j x.2.1 hx.2) (hM.p_sum x.2.2 x.2.1 hx.2)
          (fun j => M.fullPathUtility (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j))
          (fun j => V (t + 1) (M.next t x (π 0 Fin.elim0) j)) hle_j
        have hobj_le : M.obj t (V (t + 1)) x (π 0 Fin.elim0) ≤ V t x :=
          (hbell t hlt x hx).2 ⟨π 0 Fin.elim0, ha, rfl⟩
        rw [hrec]
        unfold obj at hobj_le
        linarith
  intro t ht x hx
  exact hmain (M.N - t) t rfl ht x hx
