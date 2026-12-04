-- Prove2me | Theorems.hex_43.hex_a3.Thm_P2M_CrystallineSemistableComparison_B_ClD_h_L_4f31eeb3b75d
-- name    : P2M_CrystallineSemistableComparison_B_ClD_h_L_4f31eeb3b75d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:00:05.600239+00:00
-- url     : https://prove2.me/theorems/43a3f8db-a062-5654-ae9b-c281cd8ea039
-- title:
--   P2 M Crystalline Semistable Comparison B Cl D h L 4f31eeb3b75d: P2 M Crystalline Semistable Comparison B Cl D h L 4f31eeb3b75d
-- statement:
--   The P2 M Crystalline Semistable Comparison B Cl D h L 4f31eeb3b75d construction uses the P2 M Crystalline Semistable Comparison B Cl D h L 4f31eeb3b75d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L233-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L233-L235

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

theorem P2M_CrystallineSemistableComparison_B_ClD_h_L_4f31eeb3b75d (k : Fin m) {X Y : NE m} (h : X ⟶ Y) (a : A) (x : (clL k ⋙ clU k ⋙ G).obj X) :
    ((clL k ⋙ clU k ⋙ G).map h).hom (D.ρ (ins k X) a x) = D.ρ (ins k Y) a (((clL k ⋙ clU k ⋙ G).map h).hom x) := by sorry

alias «CrystallineSemistableComparison».«B».«ClD».«hρL» := P2M_CrystallineSemistableComparison_B_ClD_h_L_4f31eeb3b75d
