-- Prove2me | Theorems.hex_22.hex_17.Thm_GlobalTheory_CellRep_det_upUni
-- name    : GlobalTheory.CellRep.det_upUni
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:42:07.6848+00:00
-- url     : https://prove2.me/theorems/221780ae-b0ef-52d2-b670-a7f9a6f54c5d
-- title:
--   Cell Rep: det up Uni
-- statement:
--   The Cell Rep construction uses the det up Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CellRep.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CellRep.lean#L9-L12

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_65.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ENNReal
open GlobalTheory GlobalTheory.CellRep

theorem GlobalTheory.CellRep.det_upUni {m : ℕ} {u : Matrix (Fin m) (Fin m) ℂ} (hu : u ∈ Formalism.FourierDecayAlt.C2.UTset m) : u.det = 1 := by sorry
