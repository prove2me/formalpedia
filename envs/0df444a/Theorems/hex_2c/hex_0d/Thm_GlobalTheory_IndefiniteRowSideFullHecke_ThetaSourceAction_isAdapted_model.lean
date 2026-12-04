-- Prove2me | Theorems.hex_2c.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaSourceAction_isAdapted_model
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.isAdapted_model
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:38:19.851874+00:00
-- url     : https://prove2.me/theorems/2c0d553b-c8da-52bd-b07d-7aa5a1970cee
-- title:
--   Theta Source Action: is Adapted model
-- statement:
--   The Theta Source Action construction uses the is Adapted model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaSourceAction.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaSourceAction.lean#L144-L154

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.isAdapted_model {V : HSp D} {P : D.what₂.Tau → SPar} (M : DSModel V P) (τ : D.what₂.Tau) :
    IsAdapted (gramAt D V τ) (cart M τ) (onb M τ) := by sorry
