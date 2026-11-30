-- Prove2me | Theorems.hex_06.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_CechFull_downX___cc3e1b77777a
-- name    : P2M_GlobalTheory_CompanionTheory_CechFull_downX___cc3e1b77777a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:34.473972+00:00
-- url     : https://prove2.me/theorems/068a912a-fdff-599d-8998-d1276b019a8c
-- title:
--   P2 M Global Theory Companion Theory Cech Full down X   cc3e1b77777a: P2 M Global Theory Companion Theory Cech Full down X   cc3e1b77777a
-- statement:
--   The P2 M Global Theory Companion Theory Cech Full down X   cc3e1b77777a construction uses the P2 M Global Theory Companion Theory Cech Full down X   cc3e1b77777a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechCohomologyFullSubcategoryIso.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechCohomologyFullSubcategoryIso.lean#L108-L116

import Mathlib
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_4e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechCohomologyFullSubcategoryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe u v w
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechFull
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
  (F : C ⥤ ModuleCat.{w} R) {Q : ObjectProperty C} {ι : Type} {W : ι → ObjectProperty C}

theorem P2M_GlobalTheory_CompanionTheory_CechFull_downX___cc3e1b77777a (q n : ℕ) (k : Fin (n + 2)) (x : (cechH F W q).X n) :
    (cechH (Q.ι ⋙ F) (subFam Q W) q).δ n k (downX (Q := Q) F q n x) =
      downX (Q := Q) F q (n + 1) ((cechH F W q).δ n k x) := by sorry

alias «GlobalTheory».«CompanionTheory».«CechFull».«downX_δ» := P2M_GlobalTheory_CompanionTheory_CechFull_downX___cc3e1b77777a
