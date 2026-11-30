-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.proposition_7_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:13.549728+00:00
-- url     : https://prove2.me/submissions/e47c66e9-c02b-49e4-aba6-3f92f1b3446e

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto
import Theorems.hex_84.hex_c6.Thm_CommThresholdPR_StrongConverse_proposition_B_1
import Theorems.hex_c9.hex_e7.Thm_CommThresholdPR_StrongConverse_lemma_6_1
import Theorems.hex_03.hex_a5.Thm_CommThresholdPR_StrongConverse_proposition_A_1

-- ===== inlined module P7_Ops =====

/-! # CT.P7_Ops — operational infimum helpers (owner P7) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

theorem p7_opInf_eq (S : Set ℝ) (h1 : S.Nonempty) (h2 : BddBelow S) :
    operationalInf S = sInf S := by
  unfold operationalInf
  simp [h1, h2]

section
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem p7_errSet_bdd (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ) :
    BddBelow {e | ∃ π : Protocol X Y A B, π.info μ ≤ R ∧ e = protocolError g μ π} := by
  refine ⟨0, ?_⟩
  rintro e ⟨π, -, rfl⟩
  exact protocolError_nonneg g π μ

theorem p7_icSet_bdd (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (ε : ℝ) :
    BddBelow {c | ∃ π : Protocol X Y A B, protocolError g μ π ≤ ε ∧ c = π.info μ} := by
  refine ⟨0, ?_⟩
  rintro c ⟨π, -, rfl⟩
  exact info_nonneg π μ

theorem p7_errSet_ne (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ)
    (π : Protocol X Y A B) (h : π.info μ ≤ R) :
    ({e | ∃ π : Protocol X Y A B, π.info μ ≤ R ∧ e = protocolError g μ π} : Set ℝ).Nonempty :=
  ⟨_, π, h, rfl⟩

theorem p7_icSet_ne (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (ε : ℝ)
    (π : Protocol X Y A B) (h : protocolError g μ π ≤ ε) :
    ({c | ∃ π : Protocol X Y A B, protocolError g μ π ≤ ε ∧ c = π.info μ} : Set ℝ).Nonempty :=
  ⟨_, π, h, rfl⟩

theorem p7_errorAtRate_le (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ)
    (π : Protocol X Y A B) (h : π.info μ ≤ R) :
    errorAtRate g μ R ≤ protocolError g μ π := by
  unfold errorAtRate
  rw [p7_opInf_eq _ (p7_errSet_ne g μ R π h) (p7_errSet_bdd g μ R)]
  exact csInf_le (p7_errSet_bdd g μ R) ⟨π, h, rfl⟩

theorem p7_ic_le (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (ε : ℝ)
    (π : Protocol X Y A B) (h : protocolError g μ π ≤ ε) :
    informationComplexity g μ ε ≤ π.info μ := by
  unfold informationComplexity
  rw [p7_opInf_eq _ (p7_icSet_ne g μ ε π h) (p7_icSet_bdd g μ ε)]
  exact csInf_le (p7_icSet_bdd g μ ε) ⟨π, h, rfl⟩

/-- Lower bound for `errorAtRate` given a nonempty protocol set. -/
theorem p7_le_errorAtRate (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R c : ℝ)
    (π0 : Protocol X Y A B) (h0 : π0.info μ ≤ R)
    (h : ∀ π : Protocol X Y A B, π.info μ ≤ R → c ≤ protocolError g μ π) :
    c ≤ errorAtRate g μ R := by
  unfold errorAtRate
  rw [p7_opInf_eq _ (p7_errSet_ne g μ R π0 h0) (p7_errSet_bdd g μ R)]
  refine le_csInf ⟨_, π0, h0, rfl⟩ ?_
  rintro e ⟨π, hπ, rfl⟩
  exact h π hπ

/-- Approximation property of `errorAtRate`. -/
theorem p7_exists_lt_errorAtRate (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ)
    (π0 : Protocol X Y A B) (h0 : π0.info μ ≤ R) (c : ℝ) (hc : errorAtRate g μ R < c) :
    ∃ π : Protocol X Y A B, π.info μ ≤ R ∧ protocolError g μ π < c := by
  unfold errorAtRate at hc
  rw [p7_opInf_eq _ (p7_errSet_ne g μ R π0 h0) (p7_errSet_bdd g μ R)] at hc
  obtain ⟨e, ⟨π, hπ, rfl⟩, he⟩ := exists_lt_of_csInf_lt (p7_errSet_ne g μ R π0 h0) hc
  exact ⟨π, hπ, he⟩

end

section
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

theorem p7_errorAtRate_nonneg (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ)
    (hR : 0 ≤ R) : 0 ≤ errorAtRate g μ R := by
  obtain ⟨a, b⟩ : Nonempty ((X → A) × (Y → B)) := inferInstance
  have hc := leaf_protocol_cost (X := X) (Y := Y) a b
  refine p7_le_errorAtRate g μ R 0 (DecisionTree.leaf a b).protocol ?_
    (fun π _ => protocolError_nonneg g π μ)
  rw [info_eq_zero_of_cost_eq_zero _ hc]; exact hR

end
end CommThresholdPR.StrongConverse

-- ===== inlined module P72 =====

/-! # CT.P72 — milestone `proposition_7_2` (local name `ct_proposition_7_2`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

/-- Every protocol with zero information cost has error at least the gap. -/
theorem p7_gap_le_error_of_info_zero (g : TotalRelation X Y A B) (μ : PMF (X × Y))
    (π : Protocol X Y A B) (h : π.info μ ≤ 0) : gap g μ ≤ protocolError g μ π := by
  have h0 : π.info μ = 0 := le_antisymm h (info_nonneg π μ)
  have hloc := (proposition_A_1 μ π).2.1
  obtain ⟨σ, hσc, hσe⟩ := lemma_6_1 g (π.law μ) hloc
  rw [law_map_xy, ← info_eq_infoSum, h0, mul_zero, Real.sqrt_zero, mul_zero, add_zero] at hσe
  exact (gap_le_error_of_cost_eq_zero g μ σ hσc).trans hσe

end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution (g : TotalRelation X Y A B) (μ : PMF (X × Y)) :
    (∀ R : ℝ, 0 ≤ R → R < informationComplexity g μ 0 → 0 < errorAtRate g μ R) ∧
    errorAtRate g μ 0 = gap g μ := by
  obtain ⟨a, b, hab⟩ := gameValue_attained g μ
  set π0 := (DecisionTree.leaf a b : DecisionTree X Y A B).protocol with hπ0
  have hc0 : π0.cost = 0 := leaf_protocol_cost a b
  have hi0 : π0.info μ = 0 := info_eq_zero_of_cost_eq_zero _ hc0 μ
  refine ⟨fun R hR hlt => ?_, ?_⟩
  · have hnn := p7_errorAtRate_nonneg g μ R hR
    rcases hnn.lt_or_eq with hpos | heq
    · exact hpos
    exfalso
    -- For every ε > 0, IC(ε) ≤ R.
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), informationComplexity g μ ε ≤ R := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨π, hπ, hπe⟩ := p7_exists_lt_errorAtRate g μ R π0 (by rw [hi0]; exact hR) ε
        (by rw [← heq]; exact hε)
      exact (p7_ic_le g μ ε π hπe.le).trans hπ
    have hle := le_of_tendsto (proposition_B_1 g μ) hev
    linarith
  · apply le_antisymm
    · have := p7_errorAtRate_le g μ 0 π0 (le_of_eq hi0)
      rw [leaf_protocol_error, ← hab] at this
      exact this
    · exact p7_le_errorAtRate g μ 0 _ π0 (le_of_eq hi0)
        (fun π hπ => p7_gap_le_error_of_info_zero g μ π hπ)

