-- Prove2me | Theorems.hex_22.hex_b9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_samePlace_refl
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.samePlace_refl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:36:46.292237+00:00
-- url     : https://prove2.me/theorems/22b9139b-f88d-4665-94b3-9a2fa6478d16
-- title:
--   Place Below All Powers: same Place refl
-- statement:
--   The Place Below All Powers construction uses the same Place refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L72-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L72-L72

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.samePlace_refl (i : X.Tw) (b : Bool) : SamePlace i b i b := by sorry
