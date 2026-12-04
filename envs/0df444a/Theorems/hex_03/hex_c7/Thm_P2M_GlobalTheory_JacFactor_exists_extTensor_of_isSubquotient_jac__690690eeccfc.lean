-- Prove2me | Theorems.hex_03.hex_c7.Thm_P2M_GlobalTheory_JacFactor_exists_extTensor_of_isSubquotient_jac__690690eeccfc
-- name    : P2M_GlobalTheory_JacFactor_exists_extTensor_of_isSubquotient_jac__690690eeccfc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:31:58.982628+00:00
-- url     : https://prove2.me/theorems/03c72cf7-4417-5216-986d-08e82a4035c9
-- title:
--   P2 M Global Theory Jac Factor exists ext Tensor of is Subquotient jac  690690eeccfc: P2 M Global Theory Jac Factor exists ext Tensor of is Subquotient jac  690690eeccfc
-- statement:
--   The P2 M Global Theory Jac Factor exists ext Tensor of is Subquotient jac  690690eeccfc construction uses the P2 M Global Theory Jac Factor exists ext Tensor of is Subquotient jac  690690eeccfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBijectiveOfIsSubquotient.lean#L57-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBijectiveOfIsSubquotient.lean#L57-L92

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_6f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleTensorOfJacquetSubquotient
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTensorProductHasFiniteLength
import Definitions.hex_bb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBijectiveOfIsSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory.PRep GlobalTheory.SmGL
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacFactor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_JacFactor_exists_extTensor_of_isSubquotient_jac__690690eeccfc (hGL : GlobalTheory.Published.GeometricLemma) {n : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (hπ : IsSmooth π)
    (hirr : π.IsIrreducible) {a b : ℕ} (h : a + b = n) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (GL (Fin a) k × GL (Fin b) k) Y) (hτ : τ.IsIrreducible)
    (hs : IsSubquotient τ (jac₂ (stdSum h) π)) :
    ∃ (W W' : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : AddCommGroup W') (_ : Module ℂ W')
      (σ : Representation ℂ (GL (Fin a) k) W) (ρ : Representation ℂ (GL (Fin b) k) W'),
      IsSmooth σ ∧ σ.IsIrreducible ∧ IsSmooth ρ ∧ ρ.IsIrreducible ∧ IsSubquotient τ (extTensor σ ρ) := by sorry

alias «GlobalTheory».«JacFactor».«exists_extTensor_of_isSubquotient_jac₂» := P2M_GlobalTheory_JacFactor_exists_extTensor_of_isSubquotient_jac__690690eeccfc
