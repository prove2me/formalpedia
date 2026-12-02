-- Prove2me | Theorems.hex_02.hex_2e.Thm_GlobalTheory_CompanionTheory_PrimAlgProof_cyclotomic_eq
-- name    : GlobalTheory.CompanionTheory.PrimAlgProof.cyclotomic_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:16.545172+00:00
-- url     : https://prove2.me/theorems/022e3201-d8fb-54b1-b2ef-d58ea2be85b7
-- title:
--   Prim Alg Proof: cyclotomic eq
-- statement:
--   The Prim Alg Proof construction uses the cyclotomic eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOneSubPow.lean#L63-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOneSubPow.lean#L63-L83

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_ea.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneSubPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimAlgProof
open Polynomial

theorem GlobalTheory.CompanionTheory.PrimAlgProof.cyclotomic_eq {R : Type} [CommRing R] [IsDomain R] (q : ℕ) [NeZero q] {ξ : R}
    (hξ : IsPrimitiveRoot ξ q) :
    cyclotomic q R = ∏ a : (ZMod q)ˣ, (X - C (ξ ^ (a : ZMod q).val)) := by sorry
