-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Famproj_om__fg_2dddc809d681
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:38.571124+00:00
-- url     : https://prove2.me/submissions/701833c8-96b9-4122-8c1f-e1cceb254458

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_eb.hex_0a.Thm_P2M_PositivityTheory_HtPt_Famproj_om__le_760c5ea5115d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution [IsNoetherianRing A] : D.om'.FG := by
  exact Submodule.FG.of_le D.om_lat.fg (om'_le D)
end PositivityTheory.HtPt.Famproj
