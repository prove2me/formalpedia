-- Prove2me | solution 1 for InterferenceDecision.corollary_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:16.771718+00:00
-- url     : https://prove2.me/submissions/668d3d1f-de6a-42fa-bda1-4f70f322d1d3

import Mathlib
import Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB
import Theorems.hex_56.hex_b8.Thm_InterferenceDecision_theorem_A_3
import Theorems.hex_c9.hex_a6.Thm_InterferenceDecision_fpp_limit

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace A3p
open InterferenceDecision

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Path weight of `X₀, …, X_n`. -/
noncomputable def pw (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) : ℝ :=
  μ (s 0) * ∏ j : Fin n, T (s (Fin.castSucc j)) (s (Fin.succ j))

theorem weight_eq (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) :
    ((if h : 0 < n + 1 then μ (s ⟨0, h⟩) else 1) *
      ∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then T (s i) (s ⟨i + 1, h⟩) else 1) =
      pw μ T n s := by
  unfold pw
  rw [dif_pos (Nat.succ_pos n), Fin.prod_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, dite_false, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [dif_pos (by simp)]
  rfl

theorem sum_split {n : ℕ} (F : (Fin (n + 2) → S) → ℝ) :
    ∑ s, F s = ∑ s : Fin (n + 1) → S, ∑ x, F (Fin.snoc s x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => S)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

theorem pw_snoc (μ : S → ℝ) (T : Matrix S S ℝ) (n : ℕ) (s : Fin (n + 1) → S) (x : S) :
    pw μ T (n + 1) (Fin.snoc s x) = pw μ T n s * T (s (Fin.last n)) x := by
  unfold pw
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc s x : Fin (n + 2) → S) 0 = s 0 := by
    have : (0 : Fin (n + 2)) = Fin.castSucc 0 := rfl
    rw [this, Fin.snoc_castSucc]
  rw [h0]
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  have : ∀ j : Fin n, (Fin.snoc s x : Fin (n + 2) → S) (Fin.succ (Fin.castSucc j)) = s (Fin.succ j) := by
    intro j
    rw [← Fin.castSucc_fin_succ, Fin.snoc_castSucc]
  simp only [this]
  ring

theorem pw_sum {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (n : ℕ) :
    ∑ s, pw μ T n s = 1 := by
  induction n with
  | zero =>
    rw [← hμ.2]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ (fun s => ?_)
    simp [pw]
  | succ n ih =>
    rw [sum_split]
    simp_rw [pw_snoc, ← Finset.mul_sum, hT.2, mul_one]
    exact ih

/-- The path law of the first `N` states. -/
noncomputable def W (μ : S → ℝ) (T : Matrix S S ℝ) (N : ℕ) (s : Fin N → S) : ℝ :=
  (if h : 0 < N then μ (s ⟨0, h⟩) else 1) *
    ∏ i : Fin N, if h : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, h⟩) else 1

theorem W_nonneg {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (N : ℕ)
    (s : Fin N → S) : 0 ≤ W μ T N s := by
  unfold W
  refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => ?_)
  · split_ifs
    · exact hμ.1 _
    · exact zero_le_one
  · split_ifs
    · exact hT.1 _ _
    · exact zero_le_one

theorem W_sum {μ : S → ℝ} {T : Matrix S S ℝ} (hμ : IsProbVec μ) (hT : IsStochastic T) (N : ℕ) :
    ∑ s, W μ T N s = 1 := by
  cases N with
  | zero => simp [W]
  | succ n =>
    simp_rw [W, weight_eq]
    exact pw_sum hμ hT n

lemma bernPmf_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : Bool) : 0 ≤ bernPmf a b := by
  cases b <;> simp [bernPmf] <;> linarith

lemma bernWeight_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {N : ℕ} (ζ : Fin N → Bool) :
    0 ≤ bernWeight a ζ :=
  Finset.prod_nonneg fun i _ => bernPmf_nonneg a ha0 ha1 _

lemma bern_sum_one (a : ℝ) {N : ℕ} : ∑ ζ : Fin N → Bool, bernWeight a ζ = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => bernPmf a b)]
  simp [Fintype.sum_bool, bernPmf]

/-- The trajectory weight of the A/A Markov experiment factorizes. -/
theorem traj_eq (P : Matrix S S ℝ) (g : S → ℝ) (a : ℝ) (μ : S → ℝ) (N : ℕ)
    (ω : MarkovAB.Outcome S N) :
    (MarkovAB.ofAA P g).trajWeight a μ N ω = bernWeight a ω.2 * W μ P N ω.1 := by
  unfold MarkovAB.trajWeight W
  have : ∀ z : Bool, (MarkovAB.ofAA P g).Pz z = P := by
    intro z; cases z <;> rfl
  simp only [this]
  ring

theorem traj_nonneg {P : Matrix S S ℝ} (hP : IsStochastic P) (g : S → ℝ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {μ : S → ℝ} (hμ : IsProbVec μ) (N : ℕ) (ω : MarkovAB.Outcome S N) :
    0 ≤ (MarkovAB.ofAA P g).trajWeight a μ N ω := by
  rw [traj_eq]
  exact mul_nonneg (bernWeight_nonneg a ha0 ha1 _) (W_nonneg hμ hP N _)

theorem traj_sum {P : Matrix S S ℝ} (hP : IsStochastic P) (g : S → ℝ) (a : ℝ)
    {μ : S → ℝ} (hμ : IsProbVec μ) (N : ℕ) :
    ∑ ω, (MarkovAB.ofAA P g).trajWeight a μ N ω = 1 := by
  simp_rw [traj_eq]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, bern_sum_one, one_mul]
  exact W_sum hμ hP N

end A3p

open InterferenceDecision

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ) (g : S → ℝ)
    (hP : IsStochastic P) (hirr : IsIrreducible P) (a α : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (μ : S → ℝ) (hμ : IsProbVec μ) (hV : 0 < aaMarkovV P g) :
    Tendsto (fun N => aaMarkovFPP P g a α μ N) atTop (𝓝 α) := by
  have h3 := (theorem_A_3 P g hP hirr a ha0 ha1 μ hμ).2.2 hV
  exact fpp_limit (fun N => (MarkovAB.ofAA P g).trajWeight a μ N)
    (fun _ ω => (MarkovAB.ofAA P g).tstat ω)
    (fun N ω => A3p.traj_nonneg hP g ha0.le ha1.le hμ N ω)
    (fun N => A3p.traj_sum hP g a hμ N) h3 α hα0 hα1
