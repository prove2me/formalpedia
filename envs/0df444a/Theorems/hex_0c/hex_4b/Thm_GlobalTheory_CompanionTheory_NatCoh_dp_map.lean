-- Prove2me | Theorems.hex_0c.hex_4b.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_map
-- name    : GlobalTheory.CompanionTheory.NatCoh.dp_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:07.786637+00:00
-- url     : https://prove2.me/theorems/0c4bdff1-6ab6-5a34-bc24-4159e67a14e0
-- title:
--   Nat Coh: dp map
-- statement:
--   The Nat Coh construction uses the dp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L256-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L256-L258

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)

theorem GlobalTheory.CompanionTheory.NatCoh.dp_map {n : ℕ} (g : Vv N →ₗ[R] Vv N) (φ : Ch n → Vv N) (s : Ch (n + 1)) :
    dp N (fun x => g (φ x)) s = g (dp N φ s) := by sorry
