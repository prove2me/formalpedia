-- Prove2me | solution 1 for ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal.unit_Kw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:55:37.723607+00:00
-- url     : https://prove2.me/submissions/bc3d2ca9-4381-4b07-b53f-b7a649bc0eac

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_af.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCosetOfIsTensor
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_7e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpow
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BandMono
import Definitions.hex_a3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherBis
import Definitions.hex_7d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherTer
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherMore
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9e.hex_bd.Thm_GlobalTheory_UnipVol_natCast_notMem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ResidueCardinalityNilpotence
open GlobalTheory.SumSize GlobalTheory.RowClaim
noncomputable section
open ResidueCardinalityNilpotence.GlobalTheory ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj ValuativeRel Matrix
open Formalism.BasicNotions Formalism.L2.DIV IsDedekindDomain NumberField
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7}
namespace ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
theorem _root_.solution (P : Pl D.host.E) {p : ℕ} (hp : ((p : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) (m : ℕ) (hm : m.Coprime p) :
    (m : Kw P) ≠ 0 ∧ ((m : Kw P))⁻¹ ∈ 𝒪[Kw P] := by
  have hnm : ((m : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := GlobalTheory.UnipVol.natCast_notMem hp hm
  have h1 : P.intValuation ((m : ℕ) : 𝓞 D.host.E) = 1 := (P.intValuation_eq_one_iff).2 hnm
  haveI : (Valued.v : Valuation (Kw P) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
  have e := ValuativeRel.isEquiv (valuation (Kw P)) (Valued.v : Valuation (Kw P) (WithZero (Multiplicative ℤ)))
  have h2 : (Valued.v : Valuation (Kw P) (WithZero (Multiplicative ℤ))) (m : Kw P) = 1 := by
    have e0 : (m : Kw P) = algebraMap D.host.E (Kw P) ((m : ℕ) : D.host.E) := (map_natCast _ m).symm
    have : (Valued.v : Valuation (Kw P) (WithZero (Multiplicative ℤ))) (algebraMap D.host.E (Kw P) ((m : ℕ) : D.host.E)) =
        P.valuation D.host.E ((m : ℕ) : D.host.E) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := D.host.E) P ((m : ℕ) : D.host.E)
    rw [e0, this]
    have h3 := P.valuation_of_algebraMap (K := D.host.E) ((m : ℕ) : 𝓞 D.host.E)
    have e1 : algebraMap (𝓞 D.host.E) D.host.E ((m : ℕ) : 𝓞 D.host.E) = ((m : ℕ) : D.host.E) := map_natCast _ m
    rw [← e1, h3, h1]
  have h4 : valuation (Kw P) (m : Kw P) = 1 := (e.eq_one_iff_eq_one).2 h2
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, map_zero] at h4
    exact zero_ne_one h4
  · rw [Valuation.mem_integer_iff, map_inv₀, h4, inv_one]
end ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
