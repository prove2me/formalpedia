-- Prove2me | solution 1 for SupplierLearning.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:45:35.204517+00:00
-- url     : https://prove2.me/submissions/49d825f6-2848-4131-9306-5419fff666cf

import Definitions.hex_a4.hex_1e.Def_SupplierLearning_Params
import Definitions.hex_db.hex_52.Def_SupplierLearning_Params_Standing
import Definitions.hex_3b.hex_ae.Def_SupplierLearning_Contract
import Definitions.hex_27.hex_50.Def_SupplierLearning_Params_supplierPayoff
import Definitions.hex_f6.hex_3a.Def_SupplierLearning_Params_U
import Definitions.hex_24.hex_3a.Def_SupplierLearning_Params_Feasible
import Definitions.hex_42.hex_ce.Def_SupplierLearning_Params_buyerPayoff
import Definitions.hex_1f.hex_88.Def_SupplierLearning_Params_IsOptimal
import Definitions.hex_aa.hex_a6.Def_SupplierLearning_Params_typeSurplus

open SupplierLearning

/-- Lower each reported type's first-period payment by `s θ`. -/
def SupplierLearning.shiftPay (φ : Contract) (s : SupplierType → ℝ) : Contract :=
  fun θ => { φ θ with p₁ := (φ θ).p₁ - s θ }

lemma SupplierLearning.supplierPayoff_shift (P : Params) (φ : Contract) (s : SupplierType → ℝ)
    (θ θ' : SupplierType) :
    P.supplierPayoff (shiftPay φ s) θ θ' = P.supplierPayoff φ θ θ' - s θ' := by
  simp only [Params.supplierPayoff, Params.stagePayoff, shiftPay]
  ring

lemma SupplierLearning.buyerPayoff_shift (P : Params) (φ : Contract) (s : SupplierType → ℝ) :
    P.buyerPayoff (shiftPay φ s) = P.buyerPayoff φ + (P.ν * s .l + (1 - P.ν) * s .h) := by
  simp only [Params.buyerPayoff, Params.expectType, Params.termBuyerPayoff, shiftPay]
  ring

/-- The low type gains at least as much as the high type from the high type's term. -/
lemma SupplierLearning.U_h_le (P : Params) (hP : P.Standing) {φ : Contract} (hφ : P.Feasible φ) :
    P.U φ .h ≤ P.supplierPayoff φ .l .h := by
  have hq := hφ.q₁_nonneg .h
  have hcap := hφ.capacity .h
  have hc := hP.cost_lt
  have hst : ∀ Λ Λ', P.stagePayoff .h Λ (φ .h) Λ' ≤ P.stagePayoff .l Λ (φ .h) Λ' := by
    intro Λ Λ'
    have hy := hφ.q₂_nonneg .h Λ'
    have hL : P.learnedCost .l Λ (φ .h).q₁ ≤ P.learnedCost .h Λ (φ .h).q₁ := by
      cases Λ <;> simp [Params.learnedCost, Params.cost, Params.rate, outcomeValue] <;> nlinarith
    simp only [Params.stagePayoff]
    nlinarith [mul_le_mul_of_nonneg_right hL hy]
  have hm : ∀ Λ, max (P.stagePayoff .h Λ (φ .h) false) (P.stagePayoff .h Λ (φ .h) true) ≤
      max (P.stagePayoff .l Λ (φ .h) false) (P.stagePayoff .l Λ (φ .h) true) :=
    fun Λ => max_le_max (hst Λ false) (hst Λ true)
  have h1 := hm true
  have h0 := hm false
  have hρ := hP.ρ_lt_one
  have hρ' := hP.ρ_pos
  have hδ := hP.δ_pos
  have hE : P.expectOutcome (fun Λ => max (P.stagePayoff .h Λ (φ .h) false)
        (P.stagePayoff .h Λ (φ .h) true)) ≤
      P.expectOutcome (fun Λ => max (P.stagePayoff .l Λ (φ .h) false)
        (P.stagePayoff .l Λ (φ .h) true)) := by
    simp only [Params.expectOutcome]
    nlinarith [mul_le_mul_of_nonneg_left h1 hρ'.le,
      mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ 1 - P.ρ)]
  simp only [Params.U, Params.supplierPayoff, Params.cost]
  nlinarith [mul_le_mul_of_nonneg_left hE hδ.le]

/-- Under truthful outcome reports, the buyer's term payoff is surplus minus rent. -/
lemma SupplierLearning.term_eq (P : Params) {φ : Contract} (hφ : P.Feasible φ) (θ : SupplierType) :
    P.termBuyerPayoff (φ θ) =
      P.typeSurplus θ (φ θ).q₁ ((φ θ).q₂ true) ((φ θ).q₂ false) - P.U φ θ := by
  have m : ∀ Λ, max (P.stagePayoff θ Λ (φ θ) false) (P.stagePayoff θ Λ (φ θ) true) =
      P.stagePayoff θ Λ (φ θ) Λ := by
    intro Λ
    cases Λ
    · exact max_eq_left (hφ.ic_outcome θ false true)
    · exact max_eq_right (hφ.ic_outcome θ true false)
  simp only [Params.U, Params.supplierPayoff, Params.expectOutcome, m]
  simp only [Params.termBuyerPayoff, Params.typeSurplus, Params.expectOutcome,
    Params.stagePayoff, Params.learnedCost, outcomeValue]
  ring

theorem solution (P : SupplierLearning.Params) (hP : P.Standing) {φ : SupplierLearning.Contract}
    (hφ : P.Feasible φ) :
    P.supplierPayoff φ .l .h ≤ P.U φ .l ∧
    P.U φ .h ≤ P.supplierPayoff φ .l .h ∧
    0 ≤ P.U φ .h ∧
    P.buyerPayoff φ =
      P.ν * (P.typeSurplus .l (φ .l).q₁ ((φ .l).q₂ true) ((φ .l).q₂ false) - P.U φ .l) +
        (1 - P.ν) * (P.typeSurplus .h (φ .h).q₁ ((φ .h).q₂ true) ((φ .h).q₂ false) - P.U φ .h) ∧
    (P.IsOptimal φ → P.U φ .h = 0 ∧ P.U φ .l = P.supplierPayoff φ .l .h) := by
  have h1 := hφ.ic_type .l .h
  have h2 := U_h_le P hP hφ
  have h3 := hφ.ir .h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [Params.buyerPayoff, Params.expectType, term_eq P hφ]
  · intro hopt
    set a := P.U φ .h
    set b := P.U φ .l - P.supplierPayoff φ .l .h
    let s : SupplierType → ℝ := fun θ => match θ with
      | .l => a + b
      | .h => a
    have hsp := supplierPayoff_shift P φ s
    have ea : P.supplierPayoff φ .h .h = a := rfl
    have eb : b = P.supplierPayoff φ .l .l - P.supplierPayoff φ .l .h := rfl
    have hhl : P.supplierPayoff φ .h .l ≤ a := hφ.ic_type .h .l
    have hF : P.Feasible (shiftPay φ s) := by
      refine ⟨fun θ => hφ.q₁_nonneg θ, fun θ Λ => hφ.q₂_nonneg θ Λ, fun θ => hφ.capacity θ,
        ?_, ?_, fun θ Λ Λ' => hφ.ic_outcome θ Λ Λ'⟩
      · intro θ
        cases θ <;> simp only [Params.U, hsp, s] <;> linarith
      · intro θ θ'
        cases θ <;> cases θ' <;> simp only [Params.U, hsp, s] <;> linarith
    have hle := hopt.2 _ hF
    rw [buyerPayoff_shift] at hle
    have hν := hP.ν_pos
    have hν' := hP.ν_lt_one
    have hb : 0 ≤ b := by simp only [b]; linarith
    have hs : P.ν * s .l + (1 - P.ν) * s .h = a + P.ν * b := by simp only [s]; ring
    rw [hs] at hle
    have hνb : 0 ≤ P.ν * b := mul_nonneg hν.le hb
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by
      rcases hb.lt_or_eq with h | h
      · nlinarith [mul_pos hν h]
      · exact h.symm
    exact ⟨ha0, by simp only [b] at hb0; linarith⟩
