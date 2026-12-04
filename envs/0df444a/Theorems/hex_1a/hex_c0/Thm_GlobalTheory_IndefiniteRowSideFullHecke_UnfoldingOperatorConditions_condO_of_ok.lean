-- Prove2me | Theorems.hex_1a.hex_c0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnfoldingOperatorConditions_condO_of_ok
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions.condO_of_ok
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:11.822382+00:00
-- url     : https://prove2.me/theorems/1ac05dd5-3df7-5193-8933-f98424da5a9b
-- title:
--   Unfolding Operator Conditions: cond O of ok
-- statement:
--   The Unfolding Operator Conditions construction uses the cond O of ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/UnfoldingOperatorConditions.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/UnfoldingOperatorConditions.lean#L65-L67

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnfoldingOperatorConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions
open Formalism.L2.Col Formalism.L2.Col.Loc
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions.condO_of_ok {X : Formalism.L2.Col.Fields} {SB : Finset (HeightOneSpectrum (𝓞 X.E))} {cst : LocCst X SB} (h : cst.Ok) (P : SB) :
    CondO P.1 (cst.psi P) (cst.D P) := by sorry
