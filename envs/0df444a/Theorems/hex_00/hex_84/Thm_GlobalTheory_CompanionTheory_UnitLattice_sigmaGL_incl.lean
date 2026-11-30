-- Prove2me | Theorems.hex_00.hex_84.Thm_GlobalTheory_CompanionTheory_UnitLattice_sigmaGL_incl
-- name    : GlobalTheory.CompanionTheory.UnitLattice.sigmaGL_incl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:09.444245+00:00
-- url     : https://prove2.me/theorems/00843fdb-3350-4668-a2db-f48618f1eb0a
-- title:
--   Unit Lattice: sigma GL incl
-- statement:
--   The Unit Lattice construction uses the sigma GL incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFourthProperty.lean#L155-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFourthProperty.lean#L155-L159

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_4d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFourthProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitLattice
open PositivityTheory.Rg.Tf.Loc
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.UnitLattice.sigmaGL_incl {k E : Type*} [Field k] [Field E] [Algebra k E] (σ : E ≃ₐ[k] E)
    (y : GL (Fin n) k) : sigmaGL σ (incl y) = incl y := by sorry
