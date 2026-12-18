-- Prove2me | solution 1 for GlobalTheory.DRBaseEx.pairMat_co
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:39:13.390515+00:00
-- url     : https://prove2.me/submissions/07204986-e318-4093-b3ba-30fd485b775c

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_e4.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteCurveArithModelClosure
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartSectionBound
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExists
import Definitions.hex_8c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LettersEquivFin
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_b7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatChartTop
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibre
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualEigOfHasDual
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b8.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_Sys_co_spec
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_dd.hex_bb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateUniformizationInput_IsFracImage_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_98.hex_d7.Thm_GlobalTheory_LieEmb_Bas_co_spec
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_3d.hex_46.Thm_GlobalTheory_LocM_tanEv_comb
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.ShFam GlobalTheory.VB GlobalTheory.CxPts GlobalTheory.Toroidal Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.Points
open GlobalTheory.LieVB (omega unitSec dUnit)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DRBaseEx
open Matrix GlobalTheory.HermFrame
open GlobalTheory.Twist (resM resM_resM resM_self)
open scoped ComplexOrder ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l}
  {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l}
variable {Oz : Type} [CommRing Oz] {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
  {R R' : Type} [CommRing R] [CommRing R'] {φ : c.F →+* R} {φ' : c.F →+* R'} {x : Sp R ⟶ Z.X} {x' : Sp R' ⟶ Z.X}
  {U : Z.X.Opens} {n : ℕ}
namespace GlobalTheory.DRBaseEx
theorem _root_.solution (f g : EigFrame Z φ x) (h : ⊤ ≤ x ⁻¹ᵁ U) (m : Fin n → Γ(omega Z.t.G, U)) (τ : E →+* ℂ) :
    pairMat g h m τ = (f.co g τ)ᵀ * pairMat f h m τ := by
  ext i a
  exact tanEv_comb E H Z.X Z.t R x U h _ _ (f.tan τ) _ _ (g.tan τ i) (f.co_spec g τ i) (m a)
end GlobalTheory.DRBaseEx
