-- Prove2me | Theorems.hex_0c.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_isReading_zpow
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.isReading_zpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:09:07.200885+00:00
-- url     : https://prove2.me/theorems/0cd37d2c-1ddf-5a1f-9ed8-1cd07e317563
-- title:
--   Place Below All Powers: is Reading zpow
-- statement:
--   The Place Below All Powers construction uses the is Reading zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L74-L81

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.isReading_zpow (i : X.Tw) (k : ℕ) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ)
    (hψ : ∀ g, ψ g ∈ Subgroup.zpowers (X.zk i k)) (a : ℤ) (ha : IsCoprime a (X.l i : ℤ)) :
    IsReading i i k ψ (ψ ^ a) := by sorry
