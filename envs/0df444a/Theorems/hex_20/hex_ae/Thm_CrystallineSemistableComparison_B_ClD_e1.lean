-- Prove2me | Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
-- name    : CrystallineSemistableComparison.B.ClD.e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:12:27.712645+00:00
-- url     : https://prove2.me/theorems/20ae7800-fb6b-5ad0-abec-dd2fdb54a174
-- title:
--   Cl D: e1
-- statement:
--   The Cl D construction uses the e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L187-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L187-L196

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
variable {G} {M : Type w'} [AddCommGroup M] [Module R M]
open CrystallineSemistableComparison.B.ClD
variable (D : ClD G M A)

theorem CrystallineSemistableComparison.B.ClD.e1 (k : Fin m) (S : NE m) (y : G.obj (ins k S)) :
    ∃ (n : ℕ) (x : G.obj S), D.ρ (ins k S) (D.f k ^ n) y = (G.map (leIns k S)).hom x := by sorry
