-- Prove2me | Theorems.hex_0b.hex_9e.Thm_Auto_aux_bddAbove_doublyCancellativeLift_prismForms
-- name    : Auto.aux_bddAbove_doublyCancellativeLift_prismForms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:42.309384+00:00
-- url     : https://prove2.me/theorems/0b9ecccc-a830-550d-b9e4-7b8e59461d61
-- title:
--   Auto: aux bdd Above doubly Cancellative Lift prism Forms
-- statement:
--   Auxiliary uniform upper bound for the normalized top-prism forms of the
--   lifted kernel in Proposition `Auto.doublyCancellativeKernel_memW0`.  It
--   supplies the boundedness required to interpret the manuscript supremum in
--   `doublyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7516-L7541
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7516-L7541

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

theorem Auto.aux_bddAbove_doublyCancellativeLift_prismForms
    (n J : ℕ) (hn : 1 ≤ n) (hJ : 1 ≤ J)
    (rho : Fin J → KKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    BddAbove (Set.range (fun G : NormalizedFunctionTuple n =>
      |prismBrascampLiebForm n n hn le_rfl
        (doublyCancellativeLift n J hn rho phi) (fun i x => G.1 i x)|)) := by sorry
