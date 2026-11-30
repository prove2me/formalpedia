-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueE.modF_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:56:01.059533+00:00
-- url     : https://prove2.me/submissions/ba041b35-1a8f-47f3-b2e4-37e26937f5ca

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueE
namespace CrystallineSemistableComparison.GlueE
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (A : C ⥤ CommAlgCat.{w} R) (r : R)
    (h : ∀ T, algebraMap R (A.obj T) r = 0) (T : C) (x : (CH.modF A).obj T) : r • x = 0 :=
  have hT : ∀ y : A.obj T, r • y = 0 := fun y => by rw [Algebra.smul_def, h, zero_mul]
  hT x
end CrystallineSemistableComparison.GlueE
