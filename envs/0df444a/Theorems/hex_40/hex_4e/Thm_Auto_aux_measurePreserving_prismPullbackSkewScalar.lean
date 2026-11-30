-- Prove2me | Theorems.hex_40.hex_4e.Thm_Auto_aux_measurePreserving_prismPullbackSkewScalar
-- name    : Auto.aux_measurePreserving_prismPullbackSkewScalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:26:53.865807+00:00
-- url     : https://prove2.me/theorems/404ec8e9-0bfd-5dbc-9c97-461b0dcfc65f
-- title:
--   Auto: aux measure Preserving prism Pullback Skew Scalar
-- statement:
--   The prism pullback remains Haar preserving after adjoining one scalar kernel
--   parameter.  This is the exact skew product needed to prove integrability of
--   the unintegrated lifted-kernel term in single-cancellative Cauchy--Schwarz.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1744-L1767
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1744-L1767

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

theorem Auto.aux_measurePreserving_prismPullbackSkewScalar (n k : ℕ) (hkn : k ≤ n)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
    MeasurePreserving
      (fun p : ((RealVector k × ℝ) × ℝ) × RealVector n =>
        (p.1, aux_prismPullback n k hkn h i p.1.1.1 p.1.1.2 p.2)) volume volume := by sorry
