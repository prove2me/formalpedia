-- Prove2me | solution 1 for CrystallineSemistableComparison.RelativeAugmentedComplex.cmp_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:46:58.045139+00:00
-- url     : https://prove2.me/submissions/497c612a-f4aa-479a-96eb-109ba8c0f7e9

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
import Theorems.hex_86.hex_0d.Thm_CrystallineSemistableComparison_RelativeAugmentedComplex_st_w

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
theorem _root_.solution {p q : ℕ} (f : Cn (relCn π F q) p) (c : ComposableArrows C q) :
    cmp π F (d _ p f) c = d _ p (cmp π F f c) := by
  funext s
  change (∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • (relRes π F (GlobalTheory.CatH.toLast k (s ⋙ Over.forget _))).pullC q
    (f (GlobalTheory.CatH.face k (s ⋙ Over.forget _)))) (st π c (s.obj (Fin.last (p + 1))).hom) =
    ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • cmp π F f c (GlobalTheory.CatH.face k s)
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => congrArg (fun z : F.obj (c.obj (Fin.last q)) => (-1 : ℤ) ^ (k : ℕ) • z) (a₁ := (relRes π F (GlobalTheory.CatH.toLast k (s ⋙ Over.forget _))).pullC q
    (f (GlobalTheory.CatH.face k (s ⋙ Over.forget _))) (st π c (s.obj (Fin.last (p + 1))).hom)) ?_
  refine mkS_congr π F (f (GlobalTheory.CatH.face k (s ⋙ Over.forget _))) c
    (a := fun l => (GlobalTheory.CatH.toLast k s).left ≫ (s.obj (Fin.last (p + 1))).hom ≫ π.map (c.map (homOfLE (Fin.zero_le l))))
    (a' := fun l => ((GlobalTheory.CatH.face k s).obj (Fin.last p)).hom ≫ π.map (c.map (homOfLE (Fin.zero_le l)))) (st_w π c _)
    (funext fun l => ?_)
  rw [← Category.assoc, Over.w]
end CrystallineSemistableComparison.RelativeAugmentedComplex
