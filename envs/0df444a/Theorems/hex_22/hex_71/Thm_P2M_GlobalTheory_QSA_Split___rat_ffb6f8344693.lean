-- Prove2me | Theorems.hex_22.hex_71.Thm_P2M_GlobalTheory_QSA_Split___rat_ffb6f8344693
-- name    : P2M_GlobalTheory_QSA_Split___rat_ffb6f8344693
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:15:14.498426+00:00
-- url     : https://prove2.me/theorems/2271888e-54eb-5476-8cb0-a0eae04e779d
-- title:
--   P2 M Global Theory QSA Split   rat ffb6f8344693: P2 M Global Theory QSA Split   rat ffb6f8344693
-- statement:
--   The P2 M Global Theory QSA Split   rat ffb6f8344693 construction uses the P2 M Global Theory QSA Split   rat ffb6f8344693 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationNormOneSplitQuaternionAlgebra.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationNormOneSplitQuaternionAlgebra.lean#L97-L102

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionSplitOfIsotropicNormStatement
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSL2AdelesStatement
import Definitions.hex_32.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneSplitQuaternionAlgebra
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Split
variable {F : Type} [Field F] [NumberField F] {a b : F}
variable (φ : ℍ[F, a, b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)

theorem P2M_GlobalTheory_QSA_Split___rat_ffb6f8344693 (y : ℍ[F, a, b]) : Φ φ (rat y) = (φ y).map (algebraMap F (AF F)) := by sorry

alias «GlobalTheory».«QSA».«Split».«Φ_rat» := P2M_GlobalTheory_QSA_Split___rat_ffb6f8344693
