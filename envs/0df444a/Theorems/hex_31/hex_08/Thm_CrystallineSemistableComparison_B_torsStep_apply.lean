-- Prove2me | Theorems.hex_31.hex_08.Thm_CrystallineSemistableComparison_B_torsStep_apply
-- name    : CrystallineSemistableComparison.B.torsStep_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:56:13.093787+00:00
-- url     : https://prove2.me/theorems/310849af-cf7f-568a-82d1-6c6dc36edc75
-- title:
--   B: tors Step apply
-- statement:
--   The B construction uses the tors Step apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FTors.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FTors.lean#L103-L106

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7f.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_GamDat
import Definitions.hex_70.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FKstep
import Definitions.hex_71.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FTors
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

theorem CrystallineSemistableComparison.B.torsStep_apply (L : Line j U) {e : ℕ} {S : C} (g : Gam e →* End S) (a : Gam (e + 1)) :
    (torsStep L g a : L.Ξ.obj S ⟶ L.Ξ.obj S) =
      (torsGp L S (Multiplicative.toAdd a (Fin.last e)) : L.Ξ.obj S ⟶ L.Ξ.obj S) ≫ L.Ξ.map (g (torsPi e a)) := by sorry
