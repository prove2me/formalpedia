-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_AllPowers_aux__c816bb36f90d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:57.616468+00:00
-- url     : https://prove2.me/submissions/b04747f6-97a7-4cdd-b9f3-898ea96f553b

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
import Theorems.hex_22.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_AllPowersGood_self_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
open Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X) (bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X) (E : ExpDat Y)
variable {Y bkP E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
namespace AllPowers
theorem _root_.solution {D : Formalism.BasicNotions.D7} {bkP : Formalism.MainNotions.BlochKatoReduction.BK D} {E : XD D} {N0 : D.ntw.Tw → ℕ}
    (h : AllPowers D bkP E N0) : Formalism.MainNotions.IntegralHeckeForms.aux₃ D bkP E N0 := by
  intro i hi hs eps' he hF S hS A
  obtain ⟨Q, k', ψ', h1⟩ := h i hi hs eps' he hF S hS A
  exact ⟨Q, k', ψ', h1.self_inv.1⟩
end AllPowers
end GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
