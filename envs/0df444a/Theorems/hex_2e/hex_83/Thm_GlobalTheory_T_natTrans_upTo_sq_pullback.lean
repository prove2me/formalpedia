-- Prove2me | Theorems.hex_2e.hex_83.Thm_GlobalTheory_T_natTrans_upTo_sq_pullback
-- name    : GlobalTheory.T.natTrans_upTo_sq_pullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:53.691364+00:00
-- url     : https://prove2.me/theorems/2e835bac-3279-54b6-90e8-f4b5c8dae35a
-- title:
--   T: nat Trans up To sq pullback
-- statement:
--   The T construction uses the nat Trans up To sq pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatTransUpToSqPullbackStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatTransUpToSqPullbackStatement.lean#L8-L9

import Mathlib
import Definitions.hex_af.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullback
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.natTrans_upTo_sq_pullback : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F F' : C ⥤ ModuleCat.{w} R} (α : F ⟶ F') (s : R), (∀ T, UpTo s (α.app T).hom) → ∀ n, UpTo (s ^ 2) ((Mor.ofNatTrans α).pull n) := by sorry
