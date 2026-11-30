-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.AllConjugatesGood.allPowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:12:10.913818+00:00
-- url     : https://prove2.me/submissions/54a98274-2496-4ca0-926f-6dfdf24a969e

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers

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
namespace AllConjugatesGood
theorem _root_.solution {D : Formalism.BasicNotions.D7} {bkP : Formalism.MainNotions.BlochKatoReduction.BK D} {E : XD D} {N0 : D.ntw.Tw → ℕ}
    (h : AllConjugatesGood D bkP E N0) : AllPowers D bkP E N0 := by
  intro i hi hs eps' he hF S hS A
  obtain ⟨Q, k', ψ', h1, -⟩ := h i hi hs eps' he hF S hS A
  exact ⟨Q, k', ψ', h1⟩
end AllConjugatesGood
end GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
