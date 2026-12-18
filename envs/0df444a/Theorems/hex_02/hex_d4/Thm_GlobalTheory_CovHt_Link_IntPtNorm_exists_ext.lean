-- Prove2me | Theorems.hex_02.hex_d4.Thm_GlobalTheory_CovHt_Link_IntPtNorm_exists_ext
-- name    : GlobalTheory.CovHt.Link.IntPtNorm.exists_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:20:51.266116+00:00
-- url     : https://prove2.me/theorems/02d43c70-baa3-516a-8903-9eb219c21baf
-- title:
--   Int Pt Norm: exists ext
-- statement:
--   The Int Pt Norm construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticSectionPadicBound.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticSectionPadicBound.lean#L31-L55

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_b5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponents
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_6e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeCoordinateGradedNormStatement
import Definitions.hex_24.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSectionWeightStatement
import Definitions.hex_37.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointComplexTangentVectorStatement
import Definitions.hex_2e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsIntegralCombinationStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSectionPadicBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_53.hex_58.Thm_Formalism_InvariantFactorPaths_PW_exists_ext
import Theorems.hex_ee.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_ext
import Theorems.hex_bf.hex_4c.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_exists_ext
import Theorems.hex_30.hex_6b.Thm_Formalism_MainNotions_GlobalTheoryTheory_JGD_exists_ext
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ArcPointDescent_exists_ext
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_Ex_UnitNorm_exists_ext
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_Ex_UnitVal_exists_ext
import Theorems.hex_05.hex_81.Thm_GlobalTheory_GoodCharsCompare_exists_ext
import Theorems.hex_64.hex_73.Thm_GlobalTheory_InfTypeLocal_exists_ext
import Theorems.hex_9f.hex_dc.Thm_GlobalTheory_MemLoc_FrobLaws_exists_ext
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_PolyNorm_exists_ext
import Theorems.hex_d8.hex_04.Thm_GlobalTheory_SS_Dil_exists_ext
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_SS_PlacesExt_exists_ext
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_ValuesExist_exists_ext
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_ZH_GeoModel_exists_ext
import Theorems.hex_89.hex_a7.Thm_P2M_Formalism_BasicNotions_Examples__LB_exists_ext_b6f487c55f36

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.IntPtNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.CovHt.Link.IntPtNorm.exists_ext (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) (V K : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (x : Sp K ⟶ Z.X) :
    ∃ xV : Sp V ⟶ Z.X, spMap (algebraMap V K) ≫ xV = x := by sorry
