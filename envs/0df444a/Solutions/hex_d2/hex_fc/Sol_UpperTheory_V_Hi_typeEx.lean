-- Prove2me | solution 1 for UpperTheory.V.Hi.typeEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:22:06.242658+00:00
-- url     : https://prove2.me/submissions/92b23056-0089-4fe3-8079-fe3b56fc5fce

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_a7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LocCFTAll
import Definitions.hex_b5.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_Classical
import Definitions.hex_bd.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_TypeConj
import Definitions.hex_f6.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_TypeLoc
import Definitions.hex_4a.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsTypeWeilDeligneIffMonodromyZeroCharpoly
import Definitions.hex_2a.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PiFamilyProdHomBijectiveCharacterization
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_fb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsOfHyp
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fb.hex_43.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ExistsIrreducibleTypeCharacters
import Definitions.hex_8e.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_TypeEx
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_b3.hex_a0.Thm_UpperTheory_NonzeroTypeTheory_exists_type_for_residual_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting Vl Resid LamObj UniversalOrdinaryDeterminantRing Pair)
open UpperTheory.V.HV (Coef)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.V.Hi
theorem _root_.solution :
    Af.HypothesesH → ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (s : HidaSetting l L Ω) (n : ℕ), 1 ≤ n →
    ∀ (V : s.Lev) (Q : QData V) (c : Coef l), ∀ (r : Resid V.frame c.O n) (ι : Qbar l ≃+* ℂ), ∃ (m : ℕ) (τ₀ : KT n (wt s) →* GL (Fin m) c.O), TypeFor r ι τ₀ :=
  fun P => UpperTheory.NonzeroTypeTheory.exists_type_for_residual_rep P.litN
end UpperTheory.V.Hi
