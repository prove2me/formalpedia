-- Prove2me | Theorems.hex_28.hex_66.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_NSum_map_bijective
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.NSum.map_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:55:24.720136+00:00
-- url     : https://prove2.me/theorems/2866faf6-c737-57ed-893d-3f6333dee47f
-- title:
--   NSum: map bijective
-- statement:
--   The NSum construction uses the map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinsetSum.lean#L136-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinsetSum.lean#L136-L148

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
open DirectSum
variable {κ : Type*} {R : Type*} [CommRing R]
  {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
  {V' : ℕ → Type*} [∀ n, AddCommGroup (V' n)] [∀ n, Module R (V' n)]
open GlobalTheory.CompanionTheory.FormalAlg.Lift.NSum
variable {y : κ → ∀ n, V n →ₗ[R] V (n + 1)} (hy : NOpsCommute y)
  {y' : κ → ∀ n, V' n →ₗ[R] V' (n + 1)} (hy' : NOpsCommute y')

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.NSum.map_bijective (φ : ∀ n, V n →ₗ[R] V' n) (hφ) (h : ∀ n, Function.Bijective (φ n)) :
    Function.Bijective (map hy hy' φ hφ) := by sorry
