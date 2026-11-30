-- Prove2me | Theorems.hex_40.hex_41.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_hKernelMaxScale_distance
-- name    : Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernelMaxScale_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:45:57.381271+00:00
-- url     : https://prove2.me/theorems/40419f98-1c7d-4959-99df-bab61ff48624
-- title:
--   aux case Three: scratch case Three central Lambda h Kernel Max Scale distance
-- statement:
--   The same exact `2 Δ` comparison is stable under the maximum scale used
--   in the orientation-zero H package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13026-L13052
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13026-L13052

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernelMaxScale_distance {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ)
    (hl : l.natAbs ≤ geometricDelta γ) (e m : Fin 2) :
    SequenceDistance (fun j => γ.scales i 1 (j + l + (e : ℤ) - 1))
      (aux_hKernelMaxScale γ i m) ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by sorry
