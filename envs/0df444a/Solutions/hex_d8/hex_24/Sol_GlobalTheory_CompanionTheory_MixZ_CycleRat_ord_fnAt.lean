-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.CycleRat.ord_fnAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:15:02.854976+00:00
-- url     : https://prove2.me/submissions/6bda33b9-6329-485f-a8bc-ec00b5d5cf76

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_82.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemPointIdealIffEvalCoordsZero
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_5a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticone
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
import Definitions.hex_aa.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMult
import Definitions.hex_fd.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MinimalPrimesMap
import Definitions.hex_78.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRational
import Theorems.hex_27.hex_94.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_multAt_eq
import Theorems.hex_f0.hex_74.Thm_GlobalTheory_CompanionTheory_MixZ_FnForm_fnAt_ne_zero_of_notMem_ptIdeal
import Theorems.hex_75.hex_92.Thm_GlobalTheory_ExtendLineBundle_algebraMap_germ
import Theorems.hex_5d.hex_11.Thm_GlobalTheory_OrderNorm_length_quot_ringEquiv
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsMultiHomog IsMultiHomogIdeal IsRelevant IsMultiProjPrime divSupp multAt)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.CycleRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ} {X : Scheme.{0}} [IsIntegral X] {i : X ⟶ MP ℤ m n}
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.OrbitChartMult
variable [IsClosedImmersion i] (c : ∀ k, Bk n k)
variable [IsLocallyNoetherian X]
namespace GlobalTheory.CompanionTheory.MixZ.CycleRat
theorem _root_.solution {z : X} (h1 : Order.coheight z = 1) (hz : z ∈ i ⁻¹ᵁ mchart c)
    (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c) {s : Pol n} {a : Fin (m + 1) → ℕ} (hs : IsMultiHomog s a)
    (hsP : s ∉ ptIdeal (i (genericPoint X))) :
    Scheme.ord (fnAt i c hc s) z = multAt (ptIdeal (i (genericPoint X)) ⊔ Ideal.span {s}) (ptIdeal (i z)) := by
  rw [multAt_eq c hz hs]
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨z, hz⟩ : i ⁻¹ᵁ mchart c)
  haveI : IsLocalization.AtPrime (X.presheaf.stalk z) (qOf c hz) :=
    (isAffineOpen_preimage c).isLocalization_stalk ⟨z, hz⟩
  have e1 : fnAt i c hc s = algebraMap (X.presheaf.stalk z) X.functionField
      (X.presheaf.germ _ z hz (phi i c s)) := (algebraMap_germ hz _).symm
  have ha : X.presheaf.germ _ z hz (phi i c s) ≠ 0 := fun h =>
    FnForm.fnAt_ne_zero_of_notMem_ptIdeal m n X i c hc s a hs hsP (by rw [e1, h, map_zero])
  rw [e1, ord_algebraMap h1 ha, localQuotLength]
  let e := IsLocalization.algEquiv (qOf c hz).primeCompl (Localization.AtPrime (qOf c hz)) (X.presheaf.stalk z)
  have h2 := OrderNorm.length_quot_ringEquiv e.toRingEquiv (algebraMap _ (Localization.AtPrime (qOf c hz)) (phi i c s))
  have h3 : e.toRingEquiv (algebraMap _ (Localization.AtPrime (qOf c hz)) (phi i c s)) =
      X.presheaf.germ _ z hz (phi i c s) := e.commutes _
  rw [h2, h3]
end GlobalTheory.CompanionTheory.MixZ.CycleRat
