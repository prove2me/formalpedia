-- Prove2me | Theorems.hex_17.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_CechFull_upX___ccf5ce459506
-- name    : P2M_GlobalTheory_CompanionTheory_CechFull_upX___ccf5ce459506
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:58.595254+00:00
-- url     : https://prove2.me/theorems/176da7c7-369f-5701-9aaa-bb03c0d5ffce
-- title:
--   P2 M Global Theory Companion Theory Cech Full up X   ccf5ce459506: P2 M Global Theory Companion Theory Cech Full up X   ccf5ce459506
-- statement:
--   The P2 M Global Theory Companion Theory Cech Full up X   ccf5ce459506 construction uses the P2 M Global Theory Companion Theory Cech Full up X   ccf5ce459506 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechCohomologyFullSubcategoryIso.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechCohomologyFullSubcategoryIso.lean#L98-L106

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

theorem P2M_GlobalTheory_CompanionTheory_CechFull_upX___ccf5ce459506 (hW : ∀ α, W α ≤ Q) (q n : ℕ) (k : Fin (n + 2))
    (x : (cechH (Q.ι ⋙ F) (subFam Q W) q).X n) :
    (cechH F W q).δ n k (upX F hW q n x) = upX F hW q (n + 1) ((cechH (Q.ι ⋙ F) (subFam Q W) q).δ n k x) := by sorry

alias «GlobalTheory».«CompanionTheory».«CechFull».«upX_δ» := P2M_GlobalTheory_CompanionTheory_CechFull_upX___ccf5ce459506
