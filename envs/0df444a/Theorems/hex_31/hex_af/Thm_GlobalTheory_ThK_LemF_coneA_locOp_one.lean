-- Prove2me | Theorems.hex_31.hex_af.Thm_GlobalTheory_ThK_LemF_coneA_locOp_one
-- name    : GlobalTheory.ThK.LemF.coneA_locOp_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T12:26:15.427819+00:00
-- url     : https://prove2.me/theorems/31af1396-867f-5ca5-bb82-1eeceb31d356
-- title:
--   Lem F: cone A loc Op one
-- statement:
--   The Lem F construction uses the cone A loc Op one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeLawFirstOfHyp.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeLawFirstOfHyp.lean#L38-L40

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Definitions.hex_f5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenPartitionStatement
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Definitions.hex_18.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalTriplePlaceStatement
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviShiftTransposeRelationStatement
import Definitions.hex_f0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusMemIdelesAtPlaceStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentityStatement
import Definitions.hex_f8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartEvalStabilizerStatement
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawFirstOfHyp
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LemF.coneA_locOp_one {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (om : Rep σ X W) (v : Pl F)
    {φ : (Fin n × Fin d → Fv F v) → ℂ} (hφ : φ ∈ SB (Fin n × Fin d → Fv F v)) : locOp v (om (1, 1)) φ = φ := by sorry
