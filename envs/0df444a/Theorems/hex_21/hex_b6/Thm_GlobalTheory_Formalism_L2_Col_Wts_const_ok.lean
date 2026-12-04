-- Prove2me | Theorems.hex_21.hex_b6.Thm_GlobalTheory_Formalism_L2_Col_Wts_const_ok
-- name    : GlobalTheory.Formalism.L2.Col.Wts.const_ok
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:16.940479+00:00
-- url     : https://prove2.me/theorems/21b6eda1-49bd-53ea-8aec-598f32565412
-- title:
--   Wts: const ok
-- statement:
--   The Wts construction uses the const ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L86-L88

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.L2.DIV _root_.Formalism.FrobeniusOrbits

theorem GlobalTheory.Formalism.L2.Col.Wts.const_ok {X : Fields} (Word : Type) {R : Ranks} (P : X.Tau → HCParam R) (tops : Finset X.Tau) :
    (Wts.const Word P tops).Ok := by sorry
