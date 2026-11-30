-- Prove2me | Theorems.hex_10.hex_f0.Thm_GlobalTheory_OmegaSplit_mp_colrow
-- name    : GlobalTheory.OmegaSplit.mp_colrow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:05:29.177971+00:00
-- url     : https://prove2.me/theorems/10f05678-b009-5292-8a6b-6df15f56ebef
-- title:
--   Omega Split: mp colrow
-- statement:
--   The Omega Split construction uses the mp colrow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryLieVolumeBallSplitBasisVector.lean#L44-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryLieVolumeBallSplitBasisVector.lean#L44-L81

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_56.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVector
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.OmegaSplit

theorem GlobalTheory.OmegaSplit.mp_colrow {ι : Type} [Fintype ι] (s : ι → ℂ) (hs : ∀ i, ‖s i‖ = 1) :
    MeasurePreserving (fun z : (ι → ℂ) × (ι → ℂ) =>
      ((fun i => z.1 i + Complex.I * z.2 i : ι → ℂ),
        (fun i => s i * (starRingEnd ℂ) (z.1 i) + Complex.I * (s i * (starRingEnd ℂ) (z.2 i)) : ι → ℂ)))
      (((2 : ℝ≥0∞) ^ Fintype.card ι • volume : Measure (ι → ℂ)).prod
        ((2 : ℝ≥0∞) ^ Fintype.card ι • volume : Measure (ι → ℂ)))
      ((volume : Measure (ι → ℂ)).prod volume) := by sorry
