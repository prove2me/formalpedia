-- Prove2me | Theorems.hex_38.hex_bf.Thm_GlobalTheory_CompanionTheory_SubsetSum_eval_subsetPoly
-- name    : GlobalTheory.CompanionTheory.SubsetSum.eval_subsetPoly
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:24:31.700972+00:00
-- url     : https://prove2.me/theorems/38bfa4dc-ed28-4891-a490-c4587e71620b
-- title:
--   Subset Sum: eval subset Poly
-- statement:
--   The Subset Sum construction uses the eval subset Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductSubsetSumVanishes.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductSubsetSumVanishes.lean#L19-L23

import Mathlib
import Definitions.hex_d1.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSubsetSumVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubsetSum

theorem GlobalTheory.CompanionTheory.SubsetSum.eval_subsetPoly {R : Type*} [CommRing R] (r : ℕ) (M : Multiset R) (a : R) :
    (subsetPoly r M).eval a = ((M.powersetCard r).map fun S => a - S.sum).prod := by sorry
