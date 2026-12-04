-- Prove2me | Theorems.hex_06.hex_30.Thm_P2M_CrystallineSemistableComparison_B_tors_pow___1cc606e8a87e
-- name    : P2M_CrystallineSemistableComparison_B_tors_pow___1cc606e8a87e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:12.813057+00:00
-- url     : https://prove2.me/theorems/0630b641-06b1-5a71-95b1-ce2c8e6424db
-- title:
--   P2 M Crystalline Semistable Comparison B tors pow   1cc606e8a87e: P2 M Crystalline Semistable Comparison B tors pow   1cc606e8a87e
-- statement:
--   The P2 M Crystalline Semistable Comparison B tors pow   1cc606e8a87e construction uses the P2 M Crystalline Semistable Comparison B tors pow   1cc606e8a87e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FTors.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FTors.lean#L118-L123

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

theorem P2M_CrystallineSemistableComparison_B_tors_pow___1cc606e8a87e (L : Line j U) (S : C) (m : ℕ) :
    U.map (torsGp L S m : L.Ξ.obj S ⟶ L.Ξ.obj S) (L.η S) = U.q _ ^ m * L.η S := by sorry

alias «CrystallineSemistableComparison».«B».«tors_pow_η» := P2M_CrystallineSemistableComparison_B_tors_pow___1cc606e8a87e
