-- Prove2me | Theorems.hex_0d.hex_42.Thm_GlobalTheory_KeyIntegralVal_exists_lie_matrices
-- name    : GlobalTheory.KeyIntegralVal.exists_lie_matrices
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:39:24.688487+00:00
-- url     : https://prove2.me/theorems/0d420c33-c69c-5f0f-b8d9-088de354c069
-- title:
--   Key Integral Val: exists lie matrices
-- statement:
--   The Key Integral Val construction uses the exists lie matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeySectionValuationBoundsDifferent.lean#L109-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeySectionValuationBoundsDifferent.lean#L109-L136

import Mathlib
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_e6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyScalarIsUnitOnIntegralModelsStatement
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniversalTripleFibreAtFramedPoint
import Definitions.hex_6a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DegenerationDataAtModelPointOfUniformisation
import Definitions.hex_cf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringComapEqNonunits
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyIntegralVal
open AlgebraicGeometry CategoryTheory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre

theorem GlobalTheory.KeyIntegralVal.exists_lie_matrices {R O : Type} [CommRing R] [CommRing O] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    (act : OAct O G) {n : ℕ} {w : Fin n → (epsR R ⟶ G)} (hw : IsLieBasis w) {I : Type} (τ : I → O →+* R)
    {m : I → ℕ} (u : ∀ i, Fin (m i) → (epsR R ⟶ G)) (h₁ : ∀ i k, IsTangent (u i k))
    (h₂ : ∀ i k a, (u i k ≫ act.act a).left = spMap (epsScaleR (τ i a)) ≫ (u i k).left)
    (h₃ : ∀ i x, IsTangent x → (∀ a, (x ≫ act.act a).left = spMap (epsScaleR (τ i a)) ≫ x.left) →
      ∃ cf, IsLieComb cf (u i) x) :
    ∃ (A : O →+* Matrix (Fin n) (Fin n) R) (U : ∀ i, Fin (m i) → Fin n → R),
      (∀ i (x : Fin n → R), (∀ a, (A a).mulVec x = τ i a • x) → ∃ cf : Fin (m i) → R, x = ∑ k, cf k • U i k) ∧
      (∀ i k a, (A a).mulVec (U i k) = τ i a • U i k) ∧ ∀ i k, IsLieComb (U i k) w (u i k) := by sorry
