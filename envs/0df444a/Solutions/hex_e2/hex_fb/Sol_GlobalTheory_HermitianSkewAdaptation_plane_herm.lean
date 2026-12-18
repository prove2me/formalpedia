-- Prove2me | solution 1 for GlobalTheory.HermitianSkewAdaptation.plane_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:40:32.734865+00:00
-- url     : https://prove2.me/submissions/c7cb3bcd-044a-432b-b606-67232f8a3afb

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_3d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneSplit
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirst
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSuccessorCoefficients
import Theorems.hex_a6.hex_e2.Thm_GlobalTheory_HermitianSkewAdaptation_IsSum_adapt_herm
import Theorems.hex_07.hex_bc.Thm_GlobalTheory_HermitianSkewAdaptation_isSum_of_split
import Theorems.hex_f9.hex_32.Thm_GlobalTheory_HermitianSkewAdaptation_overH_crd
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_74.hex_56.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_star_star
import Theorems.hex_9a.hex_cc.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_star_star
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HermitianSkewAdaptation
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.PlaneSkew
open GlobalTheory.AdelicU (IsSplitBasis)
open scoped Matrix
open GlobalTheory.SqStepK GlobalTheory.SqStepBig
variable {D : D7}
namespace GlobalTheory.HermitianSkewAdaptation
theorem _root_.solution {B : Base D.host.F D.host.E} (hB : B.IsGood D.sp.cm.sig) {S S₁ : HSp D} {Λ Λ₁ ι x y}
    (hs : PlaneSplit S S₁ Λ Λ₁ ι x y) {c : D.host.E} (hc : c ≠ 0) {Y : Spc D.host.F D.host.E S.rank}
    {Y₁ : Spc D.host.F D.host.E S₁.rank} (o : OverH c S Λ Y) (o₁ : OverH c S₁ Λ₁ Y₁) {r s r₁ s₁ : ℕ}
    (hY : Y.IsHerm D.sp.cm.sig B r s) (hY₁ : Y₁.IsHerm D.sp.cm.sig B r₁ s₁) {i₀ i₁ : ℕ} (h01 : i₀ < i₁) (h1n : i₁ < S.rank) :
    ∃ Y' H, (reS Y Y').IsHerm D.sp.cm.sig B r s ∧ Plane.IsAdapted D.sp.cm.sig B H (reS Y Y') Y₁ i₀ i₁ := by
  obtain ⟨x', y', ι', h, -⟩ := isSum_of_split hs (ε := starRingEnd _) star_star hc Y Y₁ (overH_crd o).1 (overH_crd o₁).1
    (overH_crd o).2 (overH_crd o₁).2
  exact h.adapt_herm hB.cm hs.1 hY hY₁ h01 h1n
end GlobalTheory.HermitianSkewAdaptation
