-- Prove2me | Theorems.hex_06.hex_e3.Thm_P2M_CrystallineSemistableComparison_B_cl__d_7403dd20d39c
-- name    : P2M_CrystallineSemistableComparison_B_cl__d_7403dd20d39c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:00:45.644242+00:00
-- url     : https://prove2.me/theorems/06e3e683-0d17-5e23-929f-7f75a78cc781
-- title:
--   P2 M Crystalline Semistable Comparison B cl  d 7403dd20d39c: P2 M Crystalline Semistable Comparison B cl  d 7403dd20d39c
-- statement:
--   The P2 M Crystalline Semistable Comparison B cl  d 7403dd20d39c construction uses the P2 M Crystalline Semistable Comparison B cl  d 7403dd20d39c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L164-L166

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

theorem P2M_CrystallineSemistableComparison_B_cl__d_7403dd20d39c (k : Fin m) (p : ℕ) (z : Cn G p) :
    d (clL k ⋙ clU k ⋙ G) p (clα G k p z) = clα G k (p + 1) (d G p z) := by sorry

alias «CrystallineSemistableComparison».«B».«clα_d» := P2M_CrystallineSemistableComparison_B_cl__d_7403dd20d39c
