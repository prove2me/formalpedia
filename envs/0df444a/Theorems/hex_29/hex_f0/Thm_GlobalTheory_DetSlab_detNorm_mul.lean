-- Prove2me | Theorems.hex_29.hex_f0.Thm_GlobalTheory_DetSlab_detNorm_mul
-- name    : GlobalTheory.DetSlab.detNorm_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:16:06.545054+00:00
-- url     : https://prove2.me/theorems/29f01aaa-e078-4261-b05b-92a142763215
-- title:
--   Det Slab: det Norm mul
-- statement:
--   The Det Slab construction uses the det Norm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeftQuotientCovolumeWithDensityDetNormSq.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeftQuotientCovolumeWithDensityDetNormSq.lean#L14-L19

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_e0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSq
import Theorems.hex_73.hex_9a.Thm_GlobalTheory_LatDom_detNorm_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.DetSlab
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.DetSlab.detNorm_mul (x y : MatInf E j) : detNorm E j (x * y) = detNorm E j x * detNorm E j y := by sorry
