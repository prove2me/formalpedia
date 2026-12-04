-- Prove2me | Theorems.hex_40.hex_2f.Thm_CrystallineSemistableComparison_B_cl_res
-- name    : CrystallineSemistableComparison.B.cl_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:22.902775+00:00
-- url     : https://prove2.me/theorems/402f391a-6ee2-54c9-ad6c-637f4774b921
-- title:
--   B: cl res
-- statement:
--   The B construction uses the cl res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L142-L150

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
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
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
variable {m : ℕ} (G : NE m ⥤ ModuleCat.{w} R)

theorem CrystallineSemistableComparison.B.cl_res (k : Fin m) :
    (cx (clL k ⋙ clU k ⋙ G)).ResUpTo 1 ((Mor.restrict (clU k ⋙ G) (clL k)).hom.f 0 ∘ₗ
      aug (clU k ⋙ G) fun T => ((clU k ⋙ G).map ((clInit k).to T)).hom) := by sorry
