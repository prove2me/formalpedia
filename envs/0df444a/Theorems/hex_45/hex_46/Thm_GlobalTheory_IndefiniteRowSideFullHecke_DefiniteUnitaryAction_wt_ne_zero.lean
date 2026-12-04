-- Prove2me | Theorems.hex_45.hex_46.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteUnitaryAction_wt_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.wt_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:51.917263+00:00
-- url     : https://prove2.me/theorems/45467283-96af-5efd-b0d0-d63d2073e306
-- title:
--   Definite Unitary Action: wt ne zero
-- statement:
--   The Definite Unitary Action construction uses the wt ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L27-L29

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (σ : K →+* ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.wt_ne_zero (c : S.Cl) : (S.wt c : ℂ) ≠ 0 := by sorry
