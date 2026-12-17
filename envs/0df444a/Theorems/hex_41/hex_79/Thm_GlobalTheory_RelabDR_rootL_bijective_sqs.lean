-- Prove2me | Theorems.hex_41.hex_79.Thm_GlobalTheory_RelabDR_rootL_bijective_sqs
-- name    : GlobalTheory.RelabDR.rootL_bijective_sqs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:52:22.597768+00:00
-- url     : https://prove2.me/theorems/41795937-0b02-50fd-ac43-0776ab9a0ef9
-- title:
--   Relab DR: root L bijective sqs
-- statement:
--   The Relab DR construction uses the root L bijective sqs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormRelabelling.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormRelabelling.lean#L17-L21

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabelling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
open GlobalTheory GlobalTheory.RelabDR
variable {D : D7} (O : Setup D)

theorem GlobalTheory.RelabDR.rootL_bijective_sqs : Function.Bijective (rootL O) := by sorry
