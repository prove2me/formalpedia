-- Prove2me | Theorems.hex_3a.hex_0e.Thm_Auto_aux_measurePreserving_prismPullbackSkewTwoScalars
-- name    : Auto.aux_measurePreserving_prismPullbackSkewTwoScalars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:29:27.888645+00:00
-- url     : https://prove2.me/theorems/3a0e648e-d058-5284-a543-2c25808a049a
-- title:
--   Auto: aux measure Preserving prism Pullback Skew Two Scalars
-- statement:
--   Auxiliary lemma for Proposition `Auto.doublyCancellativeKernel_memW0`
--   and `doublyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7006-L7032
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7006-L7032

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_prismPullbackSkewTwoScalars (n k : ℕ) (hkn : k ≤ n)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    MeasurePreserving
      (fun p : (((RealVector k × ℝ) × ℝ) × ℝ) × RealVector n =>
        (p.1, aux_prismPullback n k hkn h i p.1.1.1.1 p.1.1.1.2 p.2)) volume volume := by sorry
