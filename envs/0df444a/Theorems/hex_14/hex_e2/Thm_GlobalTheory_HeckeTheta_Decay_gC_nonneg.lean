-- Prove2me | Theorems.hex_14.hex_e2.Thm_GlobalTheory_HeckeTheta_Decay_gC_nonneg
-- name    : GlobalTheory.HeckeTheta.Decay.gC_nonneg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:07:47.508359+00:00
-- url     : https://prove2.me/theorems/14e211c3-24fe-4cd9-9947-0770862d3a88
-- title:
--   Decay: g C nonneg
-- statement:
--   The Decay construction uses the g C nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableWeightedHeckeThetaKernelHalfSpace.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableWeightedHeckeThetaKernelHalfSpace.lean#L51-L51

import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormWt
import Definitions.hex_48.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussZero
import Definitions.hex_6a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableWeightedHeckeThetaKernelHalfSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.HeckeTheta GlobalTheory.HeckeTheta.Decay
open GlobalTheory.HeckeTheta
variable {I : Type} [Fintype I]

theorem GlobalTheory.HeckeTheta.Decay.gC_nonneg (n : I → ℤ) : 0 ≤ gC n := by sorry
