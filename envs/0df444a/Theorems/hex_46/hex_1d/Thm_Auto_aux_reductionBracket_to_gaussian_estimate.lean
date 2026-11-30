-- Prove2me | Theorems.hex_46.hex_1d.Thm_Auto_aux_reductionBracket_to_gaussian_estimate
-- name    : Auto.aux_reductionBracket_to_gaussian_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:26.391187+00:00
-- url     : https://prove2.me/theorems/461d4e9f-2e74-5d09-9591-48fac92c7e1b
-- title:
--   Auto: aux reduction Bracket to gaussian estimate
-- statement:
--   Converts the tagged bracket witness into its Gaussian series majorant
--   without collapsing coincident decoded scale pairs.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5550-L5631
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5550-L5631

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

theorem Auto.aux_reductionBracket_to_gaussian_estimate {n : ℕ} (D : ReductionData)
    (h : ℕ) (w : aux_ReductionBracketDominationWitness (n := n) D h)
    (hC : 0 ≤ C_increaseDataBracketDomination) (j : ℤ) (v : RealPlane) :
    |reductionNKernel n D h j v| ≤
      C_increaseDataGaussianExpansion * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ∑ b ∈ w.B, twoDimensionalGaussian
            (fun r => gaussianExpansionPair (w.scales b) m r j) (w.orientation b) v := by sorry
