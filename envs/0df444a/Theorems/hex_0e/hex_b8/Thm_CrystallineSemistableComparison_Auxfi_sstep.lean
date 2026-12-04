-- Prove2me | Theorems.hex_0e.hex_b8.Thm_CrystallineSemistableComparison_Auxfi_sstep
-- name    : CrystallineSemistableComparison.Auxfi.sstep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:59:40.336651+00:00
-- url     : https://prove2.me/theorems/0eb827d6-d1ba-5041-a359-de748f5114a3
-- title:
--   Auxfi: sstep
-- statement:
--   The Auxfi construction uses the sstep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDifferentialOneInclusion.lean#L356-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDifferentialOneInclusion.lean#L356-L393

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfi
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R)

theorem CrystallineSemistableComparison.Auxfi.sstep (I : Ideal R) {A : C} (P : Powers j A) (hG : P.Good j F I) (n : ℕ)
    (IH : ∀ m < n, ∀ A' : C, ∀ s ∈ I,
      ExactUpTo s ((cx (elF (pts j A') (j ⋙ F))).d m) ((cx (elF (pts j A') (j ⋙ F))).d (m + 1)))
    (h0a : ∀ A' : C, ∀ s ∈ I, InjUpTo s (ptsAug j F A'))
    (h0b : ∀ A' : C, ∀ s ∈ I, ExactUpTo s (ptsAug j F A') ((cx (elF (pts j A') (j ⋙ F))).d 0))
    (a : R) (ha : a ∈ I) :
    ExactUpTo (a ^ (n + 4)) ((cx (elF (pts j A) (j ⋙ F))).d n) ((cx (elF (pts j A) (j ⋙ F))).d (n + 1)) := by sorry
