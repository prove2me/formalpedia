-- Prove2me | Theorems.hex_25.hex_97.Thm_GlobalTheory_OmegaSplit_exists_assemble
-- name    : GlobalTheory.OmegaSplit.exists_assemble
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:05:28.122297+00:00
-- url     : https://prove2.me/theorems/2597af97-d74e-5a34-ade9-693e7099a903
-- title:
--   Omega Split: exists assemble
-- statement:
--   The Omega Split construction uses the exists assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryLieVolumeBallSplitBasisVector.lean#L97-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryLieVolumeBallSplitBasisVector.lean#L97-L116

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

theorem GlobalTheory.OmegaSplit.exists_assemble {ι κ : Type} [Fintype ι] [Fintype κ] (e : Option ι ≃ κ) :
    ∃ f : (ℂ × ((ι → ℂ) × (ι → ℂ))) × (ι × ι → ℂ) → (κ × κ → ℂ),
      MeasurePreserving f (((volume : Measure ℂ).prod
        ((volume : Measure (ι → ℂ)).prod volume)).prod volume) volume ∧
      ∀ x, f x (e none, e none) = x.1.1 ∧ (∀ a, f x (e (some a), e none) = x.1.2.1 a) ∧
        (∀ b, f x (e none, e (some b)) = x.1.2.2 b) ∧
        ∀ a b, f x (e (some a), e (some b)) = x.2 (a, b) := by sorry
