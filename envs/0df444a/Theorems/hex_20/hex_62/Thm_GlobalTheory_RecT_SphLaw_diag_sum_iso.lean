-- Prove2me | Theorems.hex_20.hex_62.Thm_GlobalTheory_RecT_SphLaw_diag_sum_iso
-- name    : GlobalTheory.RecT.SphLaw.diag_sum_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:36:18.712218+00:00
-- url     : https://prove2.me/theorems/20621c86-9225-5c3b-a029-cacb8e4d0d16
-- title:
--   Sph Law: diag sum iso
-- statement:
--   The Sph Law construction uses the diag sum iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSphericalIffUnrOfLawsT.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSphericalIffUnrOfLawsT.lean#L39-L45

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_8e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalSatakeEqLanglandsQuotientUnramified
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWeilDeligneEqDiagonalInv
import Definitions.hex_f7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportOfPrincipalSeriesSubquotient
import Definitions.hex_d1.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRecTOfIsRec
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_cd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsExhaustionGLHolds
import Definitions.hex_77.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsMultisegmentsOutright
import Definitions.hex_89.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StandardCosocleGLHolds
import Definitions.hex_b0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentRepresentation
import Definitions.hex_4d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrothendieckRingPolynomialOutright
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_34.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaOfFiltration
import Definitions.hex_cc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaFiltrationHolds
import Definitions.hex_a0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalIffUnrOfLawsT
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum
import Theorems.hex_87.hex_bd.Thm_GroundTheory_Automorphic_ContragredientTranspose_ContCoeff_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.RecT
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RecT GlobalTheory.RecT.SphLaw
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.RecT.SphLaw.diag_sum_iso {n : ℕ} (c : Fin (n + 1) → ℂˣ) :
    ((WDRep.diag h fun _ : Fin 1 => c 0).sum (WDRep.diag h fun i : Fin n => c i.succ)).Iso (WDRep.diag h c) := by sorry
