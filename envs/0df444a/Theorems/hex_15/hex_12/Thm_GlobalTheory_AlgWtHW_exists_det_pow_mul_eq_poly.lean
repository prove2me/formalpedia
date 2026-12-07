-- Prove2me | Theorems.hex_15.hex_12.Thm_GlobalTheory_AlgWtHW_exists_det_pow_mul_eq_poly
-- name    : GlobalTheory.AlgWtHW.exists_det_pow_mul_eq_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:19:07.665993+00:00
-- url     : https://prove2.me/theorems/15125e15-aaa2-5a71-9e40-3bf31102a7a7
-- title:
--   Alg Wt HW: exists det pow mul eq poly
-- statement:
--   The Alg Wt HW construction uses the exists det pow mul eq poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualWeylModuleIntertwinesGLOfUnitaryGroup.lean#L46-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualWeylModuleIntertwinesGLOfUnitaryGroup.lean#L46-L70

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_f2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAt
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_ab.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanUnitaryPointsEquivUnitaryGroupStatement
import Definitions.hex_77.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylModuleIntertwinesGLOfUnitaryGroup
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.AlgWtHW

theorem GlobalTheory.AlgWtHW.exists_det_pow_mul_eq_poly {n : ℕ} (Q : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ), ∀ B : GL (Fin n) ℂ,
      B.val.det ^ d * MvPolynomial.eval (Sum.elim (fun p => B.val p.1 p.2) (fun p => (B⁻¹).val p.1 p.2)) Q =
        MvPolynomial.eval (fun p => B.val p.1 p.2) P := by sorry
