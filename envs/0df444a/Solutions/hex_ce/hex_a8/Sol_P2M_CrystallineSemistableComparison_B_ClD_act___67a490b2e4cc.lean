-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_B_ClD_act___67a490b2e4cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:08:18.28662+00:00
-- url     : https://prove2.me/submissions/0f1c93ce-40a7-41b0-8d8a-001370a8ee05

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
open CrystallineSemistableComparison.B.ClD
variable {R : Type} [CommRing R] {A : Type} [CommRing A] {m : ℕ} {G : NE m ⥤ ModuleCat.{w} R}
  {M : Type w'} [AddCommGroup M] [Module R M] (D : ClD G M A)
namespace CrystallineSemistableComparison.B.ClD
theorem _root_.solution (k : Fin m) (p : ℕ) (a : A) (z : Cn G p) :
    clα G k p (clAct G D.ρ p a z) = clAct (clL k ⋙ clU k ⋙ G) (fun S => D.ρ (ins k S)) p a (clα G k p z) :=
  funext fun _ => D.hρ _ a _
end CrystallineSemistableComparison.B.ClD
