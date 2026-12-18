-- Prove2me | solution 1 for RiskBasedADL.shortfall_bankruptcy_price_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:22:52.749531+00:00
-- url     : https://prove2.me/submissions/525ff36d-6c32-4346-a5ca-c2cedd582d4b

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions

open RiskBasedADL RiskBasedADL.SingleAssetModel

theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22) :
    ∀ i, ∀ x ∈ Set.Icc 0 (M.q i), ∀ p : ℝ,
      (x < M.q i → M.shortfall i x p = (M.q i - x) * max (p - M.pzR i x) 0) ∧
      (x = M.q i → M.shortfall i x p = 0) := by
  intro i x _ p
  have hE := h22 i
  unfold Assumption22 E at hE
  constructor
  · intro hx
    have hpos : 0 < M.q i - x := by linarith
    rw [mul_max_of_nonneg _ _ hpos.le, mul_zero]
    unfold shortfall equity pzR
    congr 1
    field_simp
    ring
  · intro hx
    unfold shortfall equity
    subst hx
    apply max_eq_right
    nlinarith
