-- Prove2me | Theorems.hex_39.hex_6f.Thm_GlobalTheory_CompanionTheory_NatCoh_face_EE
-- name    : GlobalTheory.CompanionTheory.NatCoh.face_EE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:08:14.048385+00:00
-- url     : https://prove2.me/theorems/396f7324-46f9-56ea-89cc-b5c7281c984b
-- title:
--   Nat Coh: face EE
-- statement:
--   The Nat Coh construction uses the face EE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L160-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L160-L175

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

theorem GlobalTheory.CompanionTheory.NatCoh.face_EE {p : ℕ} (a b : ℕ) (m : Ch p) :
    face (Fin.last (p + 1)).castSucc (E b (E a m)) = E (a + b) m := by sorry
