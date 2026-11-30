-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueE.H_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:55:48.890787+00:00
-- url     : https://prove2.me/submissions/818aae7e-3e55-4ba9-85f1-0f2be64bb9bd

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
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) (r : R)
    (h : ∀ (T : C) (x : F.obj T), r • x = 0) (j : ℕ) (x : CH.H F j) : r • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [← Submodule.Quotient.mk_smul]
    have hz : r • z = 0 := Subtype.ext (funext fun s => h _ (z.1 s))
    rw [hz, Submodule.Quotient.mk_zero]
end CrystallineSemistableComparison.GlueE
