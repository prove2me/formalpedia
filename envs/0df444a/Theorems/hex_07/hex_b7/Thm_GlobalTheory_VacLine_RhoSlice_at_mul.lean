-- Prove2me | Theorems.hex_07.hex_b7.Thm_GlobalTheory_VacLine_RhoSlice_at_mul
-- name    : GlobalTheory.VacLine.RhoSlice.at_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:44:52.226265+00:00
-- url     : https://prove2.me/theorems/07b7044a-73bc-5af2-b7ce-da892ad2e374
-- title:
--   Rho Slice: at mul
-- statement:
--   The Rho Slice construction uses the at mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L13-L15

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSliceFiniteOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open GlobalTheory GlobalTheory.VacLine GlobalTheory.VacLine.RhoSlice
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.VacLine.RhoSlice.at_mul {v : Pl F} {b : AF F} (hb : At (evFin F v) b) (a : AF F) : At (evFin F v) (a * b) := by sorry
