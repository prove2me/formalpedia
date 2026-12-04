-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfi.s0a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:14:31.82217+00:00
-- url     : https://prove2.me/submissions/3d174121-5994-47f8-871f-d0e9a3f82ebf

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion
import Theorems.hex_89.hex_c9.Thm_CrystallineSemistableComparison_Auxfi_map_iso_inj
import Theorems.hex_a9.hex_d7.Thm_CrystallineSemistableComparison_Auxfi_ptsAug_eval
import Theorems.hex_39.hex_57.Thm_CrystallineSemistableComparison_Auxfi_cechDifferential_zero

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
namespace CrystallineSemistableComparison.Auxfi
theorem _root_.solution (I : Ideal R) {A : C} (P : Powers j A) (hG : P.Good j F I) (a : R) (ha : a ∈ I) :
    InjUpTo (a ^ 2) (ptsAug j F A) := by
  intro x hx
  obtain ⟨-, hex, t0, g, -, halm⟩ := hG
  have h1 : (F.map g).hom ((F.map P.f).hom x) = 0 := by
    have := congrFun hx (ComposableArrows.mk₀ (⟨t0, P.f ≫ g⟩ : (pts j A).Elements))
    rw [ptsAug_eval, F.map_comp] at this
    exact this
  have h2 := (halm a ha).1 _ h1
  have h3 : P.dK j F 0 ((F.map (P.a 0)).hom (a • x)) = 0 := by
    rw [cechDifferential_zero, ← ModuleCat.comp_apply, ← F.map_comp, P.aδ, ← P.w 1 0, F.map_comp, ModuleCat.comp_apply, map_smul, h2,
      map_zero]
  have h4 := (hex a ha).1 _ h3
  rw [← map_smul] at h4
  have := P.iso0
  apply map_iso_inj F (P.a 0)
  rw [pow_two, mul_smul, h4, map_zero]
end CrystallineSemistableComparison.Auxfi
