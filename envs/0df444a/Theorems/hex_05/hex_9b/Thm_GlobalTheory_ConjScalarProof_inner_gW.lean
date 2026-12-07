-- Prove2me | Theorems.hex_05.hex_9b.Thm_GlobalTheory_ConjScalarProof_inner_gW
-- name    : GlobalTheory.ConjScalarProof.inner_gW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:28.196101+00:00
-- url     : https://prove2.me/theorems/059b3db6-0489-56b7-84e7-7d78bbfabb6a
-- title:
--   Conj Scalar Proof: inner g W
-- statement:
--   The Conj Scalar Proof construction uses the inner g W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateDatumLiftScalarOfInnerProductFormula.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateDatumLiftScalarOfInnerProductFormula.lean#L19-L21

import Definitions.hex_26.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarAtOf
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSection
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_a8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicLiftDatumOfConjugateLiftDatumStatement
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointConjugateThetaLiftEqVectorValuedLiftStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumInnerEqSumVectorThetaLiftsStatement
import Definitions.hex_81.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarInnerProductFormulaUnitCoefficientStatement
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateDatumLiftScalarOfInnerProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjScalarProof
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}

theorem GlobalTheory.ConjScalarProof.inner_gW (hC : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (g : G) (x y : (R.HW i σ).H) :
    ⟪R.gW i σ g x, R.gW i σ g y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
