-- Prove2me | Theorems.hex_2a.hex_fb.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_add
-- name    : GlobalTheory.CompanionTheory.NatCoh.dp_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:06.173252+00:00
-- url     : https://prove2.me/theorems/2afb1d63-8dc5-5e0a-8c6a-305684f704c7
-- title:
--   Nat Coh: dp add
-- statement:
--   The Nat Coh construction uses the dp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L247-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L247-L249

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

theorem GlobalTheory.CompanionTheory.NatCoh.dp_add {n : ℕ} (φ ψ : Ch n → Vv N) (s : Ch (n + 1)) :
    dp N (fun x => φ x + ψ x) s = dp N φ s + dp N ψ s := by sorry
