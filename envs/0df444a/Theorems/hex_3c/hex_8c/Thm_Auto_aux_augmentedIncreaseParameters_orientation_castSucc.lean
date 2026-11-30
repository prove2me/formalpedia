-- Prove2me | Theorems.hex_3c.hex_8c.Thm_Auto_aux_augmentedIncreaseParameters_orientation_castSucc
-- name    : Auto.aux_augmentedIncreaseParameters_orientation_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:43.42982+00:00
-- url     : https://prove2.me/theorems/3c8ccd4d-73b6-596d-93e5-904c0a21719d
-- title:
--   Auto: aux augmented Increase Parameters orientation cast Succ
-- statement:
--   The old-coordinate orientations of the augmented parameters.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L285-L291
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L285-L291

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_augmentedIncreaseParameters_orientation_castSucc {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1} (i : Fin γ.k)
    (ι : MultiplierIndex γ) {C : ℝ} (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (q : Fin γ.k) :
    (aux_augmentedIncreaseParameters γ i ι w b hb m).orientation q.castSucc =
      if q = i then w.orientation b else γ.orientation q := by sorry
