-- Prove2me | Theorems.hex_36.hex_52.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_of_mem_grading
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps.of_mem_grading
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:55:37.988128+00:00
-- url     : https://prove2.me/theorems/3652e6b5-0c63-50d2-a636-774ae3648124
-- title:
--   Bi Ops: of mem grading
-- statement:
--   The Bi Ops construction uses the of mem grading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinsetSum.lean#L206-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinsetSum.lean#L206-L207

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_GrSum_of_mem_grading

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
variable {ι κ : Type} {R : Type} [CommRing R]
  {W : ℕ → ℤ → Type} [∀ e t, AddCommGroup (W e t)] [∀ e t, Module R (W e t)]
  {W' : ℕ → ℤ → Type} [∀ e t, AddCommGroup (W' e t)] [∀ e t, Module R (W' e t)]
open GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps
variable (D : BiOps (R := R) W ι κ) (D' : BiOps (R := R) W' ι κ)

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps.of_mem_grading (e : ℕ) (t : ℤ) (a : W e t) : D.of e t a ∈ D.grading t := by sorry
