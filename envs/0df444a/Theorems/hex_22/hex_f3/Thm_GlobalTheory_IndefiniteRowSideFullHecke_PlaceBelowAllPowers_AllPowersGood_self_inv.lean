-- Prove2me | Theorems.hex_22.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_AllPowersGood_self_inv
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.AllPowersGood.self_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:51:01.872614+00:00
-- url     : https://prove2.me/theorems/22f3a325-f4c6-51ec-92c9-66e9050d5434
-- title:
--   All Powers Good: self inv
-- statement:
--   The All Powers Good construction uses the self inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L85-L91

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.AllPowersGood.self_inv {N0 : X.Tw → ℕ} {i : X.Tw} {eps' : ℝ}
    {S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)} {A Q : Finset (PlE D.host)} {k' : ℕ}
    {ψ' : X.RCG i Q →* (X.Ok i k')ˣ} (h : AllPowersGood Y bkP E N0 i eps' S A Q k' ψ') :
    GoodTw Y bkP E N0 i eps' S A Q k' ψ' ∧ GoodTw Y bkP E N0 i eps' S A Q k' ψ'⁻¹ := by sorry
