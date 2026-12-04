-- Prove2me | solution 1 for MultitaskContracts.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:17:10.420402+00:00
-- url     : https://prove2.me/submissions/9d049403-9145-4611-a8d5-00ba2c4a2bfb

import Mathlib
import Definitions.hex_9a.hex_b5.Def_MultitaskContracts_Instance
import Definitions.hex_79.hex_22.Def_MultitaskContracts_bundle
import Definitions.hex_77.hex_e8.Def_MultitaskContracts_IsAoN
import Definitions.hex_70.hex_52.Def_MultitaskContracts_Instance_StrongestIndicator
import Definitions.hex_70.hex_c2.Def_MultitaskContracts_Instance_incentivePrice
import Definitions.hex_4c.hex_cd.Def_MultitaskContracts_Instance_tStar

open MultitaskContracts Finset

namespace MultitaskEq10Aux

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The incentive price `θ(S) = (c(K) − c(S)) / (P_K(K) − P_S(K))`. -/
noncomputable def th (I : Instance K) (S : Finset K) : ℝ :=
  (I.cost univ - I.cost S) / (I.P univ univ - I.P S univ)

/-- The AoN contract paying `x` for success on all tasks. -/
noncomputable def aon (x : ℝ) : Finset K → ℝ := fun Y => if Y = univ then x else 0

theorem expect_eq (I : Instance K) (S : Finset K) (t : Finset K → ℝ) :
    I.expect S t = ∑ Y, I.P S Y * t Y := rfl

theorem implements_iff (I : Instance K) (t : Finset K → ℝ) (S : Finset K) :
    I.Implements t S ↔ ∀ S', I.expect S' t - I.cost S' ≤ I.expect S t - I.cost S := Iff.rfl

theorem sum_ineq (I : Instance K) (h3 : I.StrongestIndicator) (S : Finset K)
    (t : Finset K → ℝ) (ht : ∀ Y, 0 ≤ t Y) :
    I.P S univ * I.expect univ t ≤ I.P univ univ * I.expect S t := by
  simp only [expect_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  calc I.P S univ * (I.P univ Y * t Y) = (I.P univ Y * I.P S univ) * t Y := by ring
    _ ≤ (I.P univ univ * I.P S Y) * t Y := mul_le_mul_of_nonneg_right (h3 S Y) (ht Y)
    _ = I.P univ univ * (I.P S Y * t Y) := by ring

theorem P_le_p (I : Instance K) (k : K) : I.P univ univ ≤ I.p k := by
  rw [← I.marginal_mem univ k (mem_univ k)]
  exact Finset.single_le_sum (f := fun Y => I.P univ Y) (fun Y _ => I.P_nonneg _ _)
    (by simp)

theorem gap_pos (I : Instance K) (h3 : I.StrongestIndicator) (S : Finset K) (hS : S ≠ univ) :
    0 < I.P univ univ - I.P S univ := by
  obtain ⟨k, hk⟩ : ∃ k, k ∉ S := by
    by_contra h
    exact hS (Finset.eq_univ_iff_forall.2 fun k => not_not.1 fun hk => h ⟨k, hk⟩)
  have hsum : I.p k * I.P S univ ≤ I.P univ univ * I.q k := by
    rw [← I.marginal_mem univ k (mem_univ k), ← I.marginal_not_mem S k hk, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun Y _ => h3 S Y
  have ha := I.P_univ_univ_pos
  have hp := P_le_p I k
  have hq := I.q_lt_p k
  by_contra hc
  rw [not_lt] at hc
  have h1 : I.p k * I.P univ univ ≤ I.p k * I.P S univ :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : I.P univ univ * I.q k < I.P univ univ * I.p k := mul_lt_mul_of_pos_left hq ha
  linarith

theorem expect_aon (I : Instance K) (S : Finset K) (t : Finset K → ℝ) (ht : IsAoN t) :
    I.expect S t = I.P S univ * t univ := by
  rw [expect_eq]
  exact Finset.sum_eq_single univ (fun Y _ hY => by rw [ht.2 Y hY, mul_zero]) (by simp)

/-- An AoN contract implements `K` iff `t(K) ≥ θ(S)` for every `S ⊊ K`. -/
theorem aon_implements_iff (I : Instance K) (h3 : I.StrongestIndicator) (t : Finset K → ℝ)
    (ht : IsAoN t) : I.Implements t univ ↔ ∀ S, S ≠ univ → th I S ≤ t univ := by
  rw [implements_iff]
  simp only [expect_aon I _ t ht]
  constructor
  · intro h S hS
    rw [th, div_le_iff₀ (gap_pos I h3 S hS)]
    have := h S
    nlinarith
  · intro h S
    by_cases hS : S = univ
    · subst hS
      exact le_refl _
    · have := h S hS
      rw [th, div_le_iff₀ (gap_pos I h3 S hS)] at this
      nlinarith

theorem expect_nonneg (I : Instance K) (S : Finset K) (t : Finset K → ℝ) (ht : t ∈ bundle K) :
    0 ≤ I.expect S t :=
  Finset.sum_nonneg fun Y _ => mul_nonneg (I.P_nonneg _ _) (ht Y)

/-- Every bundle contract implementing `K` pays at least `P_K(K) θ(S)` in expectation. -/
theorem lower (I : Instance K) (h3 : I.StrongestIndicator) (t : Finset K → ℝ)
    (htb : t ∈ bundle K) (hI : I.Implements t univ) (S : Finset K) (hS : S ≠ univ) :
    th I S ≤ I.expect univ t / I.P univ univ := by
  have ha := I.P_univ_univ_pos
  have hg := gap_pos I h3 S hS
  rw [th, div_le_div_iff₀ hg ha]
  have h1 := (implements_iff I t univ).1 hI S
  have h2 := sum_ineq I h3 S t htb
  have h4 : (I.cost univ - I.cost S) * I.P univ univ ≤
      (I.expect univ t - I.expect S t) * I.P univ univ :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  nlinarith

theorem isAoN_aon (x : ℝ) (hx : 0 ≤ x) : IsAoN (aon (K := K) x) := by
  refine ⟨fun Y => ?_, fun Y hY => by simp [aon, hY]⟩
  unfold aon
  split_ifs
  · exact hx
  · exact le_refl 0

/-- The AoN contract at the least feasible `t(K)` is optimal over all bundle contracts. -/
theorem value (I : Instance K) (h3 : I.StrongestIndicator) (x : ℝ) (hx0 : 0 ≤ x)
    (hfeas : ∀ S, S ≠ univ → th I S ≤ x)
    (hmin : ∀ y, 0 ≤ y → (∀ S, S ≠ univ → th I S ≤ y) → x ≤ y) :
    IsAoN (aon (K := K) x) ∧ I.Implements (aon x) univ ∧
      I.expect univ (aon x) = I.P univ univ * x ∧
      I.optMinPay (bundle K) = ENNReal.ofReal (I.P univ univ * x) := by
  have hA := isAoN_aon (K := K) x hx0
  have hx : aon (K := K) x univ = x := by simp [aon]
  have hImp : I.Implements (aon x) univ :=
    (aon_implements_iff I h3 _ hA).2 fun S hS => by rw [hx]; exact hfeas S hS
  have hE : I.expect univ (aon x) = I.P univ univ * x := by rw [expect_aon I _ _ hA, hx]
  refine ⟨hA, hImp, hE, ?_⟩
  simp only [Instance.optMinPay, ContractSetting.optMinPay, ContractSetting.optFixedBudget]
  apply le_antisymm
  · refine iInf₂_le_of_le x hx0 (iInf₂_le_of_le (aon x) ⟨hA.1, hImp, fun Y => ?_⟩ ?_)
    · unfold aon
      split_ifs
      · exact le_refl x
      · exact hx0
    · exact le_of_eq (congrArg ENNReal.ofReal hE)
  · refine le_iInf₂ fun B _ => le_iInf₂ fun t ht => ENNReal.ofReal_le_ofReal ?_
    have ha := I.P_univ_univ_pos
    have htb : t ∈ bundle K := ht.1
    have hI : I.Implements t univ := ht.2.1
    have hle : x ≤ I.expect univ t / I.P univ univ :=
      hmin _ (div_nonneg (expect_nonneg I _ t htb) ha.le) (lower I h3 t htb hI)
    have : I.P univ univ * x ≤ I.P univ univ * (I.expect univ t / I.P univ univ) :=
      mul_le_mul_of_nonneg_left hle ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at this
    exact this

end MultitaskEq10Aux

open MultitaskEq10Aux in
theorem solution {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] (I : Instance K)
    (h3 : I.StrongestIndicator) :
    (∀ t : Finset K → ℝ, IsAoN t →
      (I.Implements t Finset.univ ↔ ∀ S ∈ deviations K, I.incentivePrice S ≤ t Finset.univ)) ∧
    I.optMinPay (bundle K) = ENNReal.ofReal (I.P Finset.univ Finset.univ * I.tStar) := by
  have hth : ∀ S, I.incentivePrice S = th I S := fun _ => rfl
  have hdev : ∀ S, S ∈ deviations K ↔ S ≠ univ := fun S => by simp [deviations]
  have hiff : ∀ y, (∀ S ∈ deviations K, I.incentivePrice S ≤ y) ↔
      ∀ S, S ≠ univ → th I S ≤ y := fun y => by simp only [hdev, hth]
  refine ⟨fun t ht => (aon_implements_iff I h3 t ht).trans (hiff _).symm, ?_⟩
  have hempty : (∅ : Finset K) ≠ univ := Finset.univ_nonempty.ne_empty.symm
  have hx0 : 0 ≤ I.tStar := by
    refine Finset.le_sup'_of_le _ ((hdev ∅).2 hempty) ?_
    exact div_nonneg (sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.empty_subset _)
      fun k _ _ => (I.c_pos k).le)) (gap_pos I h3 ∅ hempty).le
  have hfeas : ∀ S, S ≠ univ → th I S ≤ I.tStar :=
    fun S hS => Finset.le_sup' I.incentivePrice ((hdev S).2 hS)
  have hmin : ∀ y, 0 ≤ y → (∀ S, S ≠ univ → th I S ≤ y) → I.tStar ≤ y :=
    fun y _ h => Finset.sup'_le _ _ ((hiff y).2 h)
  exact (value I h3 I.tStar hx0 hfeas hmin).2.2.2
