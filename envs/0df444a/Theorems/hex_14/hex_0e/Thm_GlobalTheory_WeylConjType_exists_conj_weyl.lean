-- Prove2me | Theorems.hex_14.hex_0e.Thm_GlobalTheory_WeylConjType_exists_conj_weyl
-- name    : GlobalTheory.WeylConjType.exists_conj_weyl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:24:04.369573+00:00
-- url     : https://prove2.me/theorems/140e8754-f5c4-5a92-a8c9-4da3c882db4b
-- title:
--   Weyl Conj Type: exists conj weyl
-- statement:
--   The Weyl Conj Type construction uses the exists conj weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjLinearIsometryCompactUnitaryTypeWeylMo.lean#L199-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjLinearIsometryCompactUnitaryTypeWeylMo.lean#L199-L339

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorProperties
import Definitions.hex_9b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitaryStatement
import Definitions.hex_ea.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNormStatement
import Definitions.hex_6a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjCoefficientsWeylModuleRowActNormFockStatement
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantPosDefFormEqSmulInnerOfIrreducibleStatement
import Definitions.hex_fc.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitaryStatement
import Definitions.hex_04.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearIsometryCompactUnitaryTypeWeylMo
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.WeylConjType

theorem GlobalTheory.WeylConjType.exists_conj_weyl : ∀ (k n : ℕ) (h : k = n) (lam : DomWeight n) (u : Fin k → ℝ), (∀ i : Fin k, u i = (lam.w (Fin.cast h i) : ℝ) + ((rhoVec k i : ℚ) : ℝ)) → ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (π : Matrix (Fin k) (Fin k) ℂ → (W →L[ℂ] W)), IsHCTypeU k u π → ∃ j : W →ₗ⋆[ℂ] MvPolynomial (Fin n × Fin n) ℂ, (∀ ξ, j ξ ∈ delSq ℂ n lam) ∧ (∀ p ∈ delSq ℂ n lam, ∃ ξ, j ξ = p) ∧ (∀ ξ η, normFock lam (j η) (j ξ) = ⟪η, ξ⟫_ℂ) ∧ ∀ g ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ ξ, j (π (g.submatrix (Fin.cast h) (Fin.cast h)) ξ) = (g.det ^ (-lam.detShift)) • Formalism.GradedWeylDivisibility.rowAct ℂ gᴴ (j ξ) := by sorry
