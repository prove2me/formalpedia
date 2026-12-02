-- Prove2me | Theorems.hex_2a.hex_cc.Thm_GlobalTheory_CompanionTheory_KapSpecProof_isLC_unique
-- name    : GlobalTheory.CompanionTheory.KapSpecProof.isLC_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:19.570183+00:00
-- url     : https://prove2.me/theorems/2acc820f-82fd-578e-8f77-eb978fe2ed50
-- title:
--   Kap Spec Proof: is LC unique
-- statement:
--   The Kap Spec Proof construction uses the is LC unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLCRes.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLCRes.lean#L45-L50

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_81.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLCRes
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KapSpecProof
variable {R : Type} [CommRing R]
variable {q : ℕ} {i : ℤ}

theorem GlobalTheory.CompanionTheory.KapSpecProof.isLC_unique (hL : LcCover) {U : Scheme.{0}} {ζ : Prim q Γ(U, ⊤)}
    {f : LocallyConstant U (ZMod q)} {x y : Sec (tw q i) U} (hx : IsLC i ζ f x) (hy : IsLC i ζ f y) :
    x = y := by sorry
