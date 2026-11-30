-- Prove2me | Theorems.hex_0d.hex_3b.Thm_Auto_aux_reduction_finite_integral_bridge
-- name    : Auto.aux_reduction_finite_integral_bridge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:34.287122+00:00
-- url     : https://prove2.me/theorems/0d3b8a94-7b5e-5d9c-9f38-e2743471880e
-- title:
--   Auto: aux reduction finite integral bridge
-- statement:
--   Pointwise finite kernel decay can be integrated occurrence by occurrence.
--   This packages the finite-sum/Fubini bookkeeping in the proof of
--   `increaseDataBracketDomination`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2756-L2785
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2756-L2785

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_finite_integral_bridge {α : Type*} (Q : Finset α)
    (C : ℝ) (rho H : ℝ → ℝ) (B : α → ℝ → ℝ)
    (_hC : 0 ≤ C) (hrho : ∀ p, 0 ≤ rho p) (hH : ∀ p, 0 ≤ H p)
    (hbound : ∀ p, H p ≤ C * ∑ q ∈ Q, B q p)
    (hint : ∀ q ∈ Q, Integrable (fun p : ℝ => rho p * B q p)) :
    (∫ p : ℝ, rho p * H p) ≤
      C * ∑ q ∈ Q, ∫ p : ℝ, rho p * B q p := by sorry
