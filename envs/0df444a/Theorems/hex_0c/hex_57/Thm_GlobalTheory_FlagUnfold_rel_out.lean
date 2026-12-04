-- Prove2me | Theorems.hex_0c.hex_57.Thm_GlobalTheory_FlagUnfold_rel_out
-- name    : GlobalTheory.FlagUnfold.rel_out
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:41:34.325616+00:00
-- url     : https://prove2.me/theorems/0c573e97-abdb-57ca-acbb-4afb6570cfd7
-- title:
--   Flag Unfold: rel out
-- statement:
--   The Flag Unfold construction uses the rel out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnfoldingBound.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnfoldingBound.lean#L85-L86

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SecondCountableFiniteAdelicUnitaryPoints
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
import Definitions.hex_0f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsSatFlag
import Definitions.hex_38.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisSaturatedIsotropicFlagStatement
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisChangeModelsStatement
import Definitions.hex_f6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagsConjugateOfSameAdaptedModelsStatement
import Definitions.hex_06.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolProdLeTsumSlices
import Definitions.hex_0d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagClassMeasureBoundLatticeStabiliserStatement
import Definitions.hex_a1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqMeasureInterFundamentalDom
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnfoldingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.FlagUnfold

theorem GlobalTheory.FlagUnfold.rel_out {α : Type} {r : α → α → Prop} (hr : Equivalence r) (x : α) : r x (Quot.out (Quot.mk r x)) := by sorry
