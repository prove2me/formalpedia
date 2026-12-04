-- Prove2me | solution 1 for CrystallineSemistableComparison.B.torsStep_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:24:09.977337+00:00
-- url     : https://prove2.me/submissions/dcc4e136-20a9-4fc8-9f41-a78bac81162c

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7f.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_GamDat
import Definitions.hex_70.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FKstep
import Definitions.hex_71.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FTors
import Theorems.hex_31.hex_08.Thm_CrystallineSemistableComparison_B_torsStep_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {j : C' ⥤ C} {U : UF C}
namespace CrystallineSemistableComparison.B
theorem _root_.solution (L : Line j U) {e : ℕ} {S : C} (g : Gam e →* End S) :
    (torsStep L g (gen (Fin.last e)) : L.Ξ.obj S ⟶ L.Ξ.obj S) = L.γ.app S := by
  have hp : torsPi e (gen (Fin.last e)) = 1 := by
    funext k
    exact Pi.single_eq_of_ne (Fin.castSucc_ne_last k) _
  rw [torsStep_apply, hp, map_one]
  show _ ≫ L.Ξ.map (𝟙 S) = _
  rw [L.Ξ.map_id, Category.comp_id]
  rw [show Multiplicative.toAdd (gen (Fin.last e)) (Fin.last e) = 1 from Pi.single_eq_same _ _, torsGp, pow_one]
end CrystallineSemistableComparison.B
