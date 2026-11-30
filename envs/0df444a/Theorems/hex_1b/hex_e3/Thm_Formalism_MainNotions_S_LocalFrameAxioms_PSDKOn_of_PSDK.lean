-- Prove2me | Theorems.hex_1b.hex_e3.Thm_Formalism_MainNotions_S_LocalFrameAxioms_PSDKOn_of_PSDK
-- name    : Formalism.MainNotions.S.LocalFrameAxioms.PSDKOn_of_PSDK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:29.243445+00:00
-- url     : https://prove2.me/theorems/1be3f36a-0b77-50f4-85be-8d26e6422db0
-- title:
--   Local Frame Axioms: PSDKOn of PSDK
-- statement:
--   The Local Frame Axioms construction uses the PSDKOn of PSDK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/PSDKOnOfPSDK.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/PSDKOnOfPSDK.lean#L43-L43

import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_63.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsGramNorm
import Definitions.hex_4e.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PSDKOnOfPSDK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Filter Topology
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ComplexOrder
variable (D : D7)

theorem Formalism.MainNotions.S.LocalFrameAxioms.PSDKOn_of_PSDK {α : Type*} {K : α → α → ℂ} (h : PSDK K) (S : Set α) : PSDKOn S K := by sorry
