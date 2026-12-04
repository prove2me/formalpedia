-- Prove2me | Theorems.hex_0f.hex_ad.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryAtAllPlaces_pairAt_smul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces.pairAt_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:34.068102+00:00
-- url     : https://prove2.me/theorems/0fad7923-63ec-50d9-909e-6fa3b879e2c0
-- title:
--   Unitary At All Places: pair At smul
-- statement:
--   The Unitary At All Places construction uses the pair At smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnitaryAtAllRows.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnitaryAtAllRows.lean#L26-L29

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitaryAtAllRows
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (σ : K →+* ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces.pairAt_smul (a b : K) (x y : S.V) :
    pairAt S σ (a • x) (b • y) = starRingEnd ℂ (σ a) * σ b * pairAt S σ x y := by sorry
