-- Prove2me | solution 1 for GlobalTheory.BlockTypeSplit.exists_hasLabel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:20:16.412944+00:00
-- url     : https://prove2.me/submissions/b4cfefad-055c-4fda-8d8d-2ad66b677e7c

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_b1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsConstituentOfRepIsoLeft
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_18.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIrreducibleTwist
import Definitions.hex_48.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParahoricBlockTypeVectorCuspidalSupportTameCharaStatement
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSplitExactTwistCountProductStatement
import Definitions.hex_87.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalTwistOfBlockTypeVectorStatement
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeviRepParabolicCharStatement
import Definitions.hex_9b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLeviBlockEigenvectorAtIdentityStatement
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InSupportMulUnramifiedCharOfIntegralEigenvectorStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharInCuspidalSupportOfJacquetSubquotientFactorStatement
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteFieldStatement
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterOfPolynomialOfCuspidalLabelStatement
import Definitions.hex_e3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceHarishChandraInducedEqProductCharactersStatement
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConstituentHarishChandraRepIffPairingNeZeroStatement
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassFunctionLabelOfLabelMapLabelStatement
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixedParahoricBlockVectorOfIdempotentStatement
import Definitions.hex_d7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCharacterParahoricInvariantStatement
import Definitions.hex_cf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetSubquotientDetCharacterFactorsIntegralStatement
import Definitions.hex_7f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetSubquotientFirstFactorOfEmptySecondBlockStatement
import Definitions.hex_d2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionEmptySecondIsSubquotientFirstStatement
import Definitions.hex_3c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientRepresentationTwoReindexingsStatement
import Definitions.hex_09.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapOfLevelTypeVectorStatement
import Definitions.hex_c0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParabolicTypeVectorOfEquivariantMapStatement
import Definitions.hex_cb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardTypeVectorOfParabolicTypeVectorStatement
import Definitions.hex_9a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdParabolicTwistedTraceSumNeZeroOfVectorStatement
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleHarishChandraOfStdTraceNeZeroStatement
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleDetTwistOfStdTraceTwoBlockStatement
import Definitions.hex_02.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLabelRootOfHarishChandraConstituentStatement
import Definitions.hex_d2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelTameCharacterStatement
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitLocalOfGreen
import Theorems.hex_c4.hex_d1.Thm_GlobalTheory_BlockTypeSplit_hasLabelO_of_mul
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4b.hex_62.Thm_GlobalTheory_T_classFunctionLabel_of_labelMap_label
import Theorems.hex_f5.hex_fe.Thm_GlobalTheory_T_isConstituent_harishChandraRep_iff_pairing_ne_zero
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_T_isCuspidalCharacterOfPolynomial_of_cuspidalLabel
import Theorems.hex_85.hex_3a.Thm_GlobalTheory_T_isCuspidalCharacter_iff_isCuspidal_GLnFiniteField
import Theorems.hex_6e.hex_48.Thm_GlobalTheory_T_trace_harishChandra_induced_eq_product_characters
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BlockTypeSplit
open ValuativeRel Polynomial
namespace GlobalTheory.BlockTypeSplit
theorem _root_.solution {p : ℕ} [Fact p.Prime] (t : Formalism.CyclotomicNorms.Fbar p →* ℂ)
    (ht : ∀ x y : Formalism.CyclotomicNorms.Fbar p, x ≠ 0 → y ≠ 0 → t x = t y → x = y) (ζ : ℕ → Formalism.CyclotomicNorms.Fbar p) (hζ : Formalism.L2.NT.IsGenSys ζ)
    (O : Formalism.IrreducibleCountingLemmas.TYPES.LabelMap (ZMod p) (Formalism.L2.NT.convC t ht ζ hζ))
    (hO : ∀ (d : ℕ) (τ : FDRep ℂ (GL (Fin d) (ZMod p))), 1 ≤ d → CategoryTheory.Simple τ →
      Formalism.IrreducibleCountingLemmas.TYPES.IsCuspidal (ZMod p) τ → Formalism.IrreducibleCountingLemmas.TYPES.HasCuspLabel (Formalism.L2.NT.convC t ht ζ hζ) τ (O.lab d τ))
    {r : ℕ} (ρ : FDRep ℂ (GL (Fin r) (ZMod p))) (hρ : CategoryTheory.Simple ρ) {f : (ZMod p)[X]}
    (h0 : Formalism.IrreducibleCountingLemmas.TYPES.zIdem ρ ≠ 0)
    (h : Formalism.IrreducibleCountingLemmas.TYPES.zIdem ρ * Formalism.L2.NT.eSerO O r f = Formalism.IrreducibleCountingLemmas.TYPES.zIdem ρ) :
    ∃ L : GlobalTheory.GLq.LabelDatum p, L.teich = t ∧ L.gen = ζ ∧ GlobalTheory.GLq.HasLabel L (fun x => ρ.character x) f := by
  let L : GlobalTheory.GLq.LabelDatum p := ⟨t, ht, ζ, fun d hd => (hζ d hd).1,
    fun d e hd he => (hζ d hd).2 (d * e) (dvd_mul_right d e) (Nat.mul_pos hd he)⟩
  exact ⟨L, rfl, rfl, GlobalTheory.T.classFunctionLabel_of_labelMap_label p L O (fun d V hd hs hc => GlobalTheory.T.isCuspidalCharacterOfPolynomial_of_cuspidalLabel p L t ht hζ rfl d V _ hd
    ((GlobalTheory.T.isCuspidalCharacter_iff_isCuspidal_GLnFiniteField p d V hd hs).2 hc) (hO d V hd hs hc)) (GlobalTheory.T.trace_harishChandra_induced_eq_product_characters p) (GlobalTheory.T.isConstituent_harishChandraRep_iff_pairing_ne_zero p) r ρ f hρ
    (hasLabelO_of_mul O ρ hρ h0 h)⟩
end GlobalTheory.BlockTypeSplit
