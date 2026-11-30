-- Prove2me | Theorems.hex_48.hex_44.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_PolyBij_poly_eq_polyEquiv
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.PolyBij.poly_eq_polyEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:29.912676+00:00
-- url     : https://prove2.me/theorems/4844bb42-50d3-5b2e-9c9e-992d4a152f40
-- title:
--   Poly Bij: poly eq poly Equiv
-- statement:
--   The Poly Bij construction uses the poly eq poly Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolyEqPolyEquiv.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolyEqPolyEquiv.lean#L51-L58

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyEqPolyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.PolyBij
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.PolyBij.poly_eq_polyEquiv (K : Type) [Field K] :
    poly n K (∅ : Finset (Fin d)) = (polyEquiv K).toAlgHom := by sorry
