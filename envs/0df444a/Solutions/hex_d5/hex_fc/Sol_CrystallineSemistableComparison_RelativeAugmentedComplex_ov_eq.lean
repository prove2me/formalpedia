-- Prove2me | solution 1 for CrystallineSemistableComparison.RelativeAugmentedComplex.ov_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:51.677807+00:00
-- url     : https://prove2.me/submissions/f77c8491-7eb2-4ad7-95c8-d3a728b8cf09

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes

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
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.RelativeAugmentedComplex
variable {R : Type} [CommRing R]
variable {C : Type u} [Category.{v} C] {I : Type t} [Category.{t'} I] (π : C ⥤ I) (F : C ⥤ ModuleCat.{w} R)
namespace CrystallineSemistableComparison.RelativeAugmentedComplex
theorem _root_.solution {Z : I} {p : ℕ} (s : ComposableArrows (Over Z) p) : ov (s ⋙ Over.forget Z) (s.obj (Fin.last p)).hom = s := by
  have e : ∀ (a : ∀ k, (s ⋙ Over.forget Z).obj k ⟶ Z) h (e : a = fun k => (s.obj k).hom), mkO (s ⋙ Over.forget Z) a h = s := by
    intro a h e; subst e; rfl
  exact e _ _ (funext fun k => Over.w (s.map _))
end CrystallineSemistableComparison.RelativeAugmentedComplex
