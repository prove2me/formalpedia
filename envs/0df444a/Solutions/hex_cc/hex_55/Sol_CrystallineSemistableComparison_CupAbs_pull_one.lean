-- Prove2me | solution 1 for CrystallineSemistableComparison.CupAbs.pull_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:16.659694+00:00
-- url     : https://prove2.me/submissions/201951b8-8d3f-462f-8a4c-09ee0009840a

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
import Theorems.hex_b5.hex_d9.Thm_P2M_CrystallineSemistableComparison_CupAbs_mapH_cls__197573da0446

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.CupAbs
universe w₁ w₂ w₃ u₁ u₂ u₃
namespace CrystallineSemistableComparison.CupAbs
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u₁} [Category.{u₂} C]
    {C' : Type u₃} [Category.{w₃} C'] {A : C ⥤ CommAlgCat.{w₁} R} {A' : C' ⥤ CommAlgCat.{w₂} R'}
    (m : CH.Mor (CH.modF A) (CH.modF A') σ) (h1 : ∀ T, m.τ T (1 : A.obj (m.G.obj T)) = (1 : A'.obj T)) :
    m.pull 0 (CH.oneH A) = CH.oneH A' :=
  mapH_cls' m.hom 0 _ _ _ _ (funext fun _ => h1 _)
end CrystallineSemistableComparison.CupAbs
