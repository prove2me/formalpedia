-- Prove2me | Theorems.hex_21.hex_63.Thm_GlobalTheory_RealWeilF_MCont_continuous_fstA
-- name    : GlobalTheory.RealWeilF.MCont.continuous_fstA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:43:46.026792+00:00
-- url     : https://prove2.me/theorems/21633870-3572-5d85-a1e9-b2b22be121fe
-- title:
--   MCont: continuous fst A
-- statement:
--   The MCont construction uses the continuous fst A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicActionRealCoordinates.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicActionRealCoordinates.lean#L12-L12

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_79.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicActionRealCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RealWeilF GlobalTheory.RealWeilF.MCont

theorem GlobalTheory.RealWeilF.MCont.continuous_fstA (F : Type) [Field F] [NumberField F] : Continuous (fstA F) := by sorry
