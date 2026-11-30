-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_realScaleMeas_apply_9cc6cc54b5ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:14:59.457229+00:00
-- url     : https://prove2.me/submissions/5f844be8-6023-43f3-85da-b0ff5f5cfaa6

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (V : HermSpace E N) (n : ℕ) (hn : 0 < n)
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution (g : RealPts V) : realScaleMeas V n hn g = realScale V n hn g := rfl
end GroundTheory.Heights₂.Heights.NineStatements
