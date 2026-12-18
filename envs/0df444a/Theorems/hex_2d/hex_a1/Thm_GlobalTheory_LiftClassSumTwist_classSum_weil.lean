-- Prove2me | Theorems.hex_2d.hex_a1.Thm_GlobalTheory_LiftClassSumTwist_classSum_weil
-- name    : GlobalTheory.LiftClassSumTwist.classSum_weil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:45:36.438637+00:00
-- url     : https://prove2.me/theorems/2da1056c-8168-53b3-bbe3-93375b39528f
-- title:
--   Lift Class Sum Twist: class Sum weil
-- statement:
--   The Lift Class Sum Twist construction uses the class Sum weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftTwistLevelFormEqUnitMulClassSum.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftTwistLevelFormEqUnitMulClassSum.lean#L86-L90

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_87.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftEqMultiplePrincipalLevelClassSum
import Definitions.hex_9f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumPrincipalLevelEqConstMulClassSum
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Definitions.hex_8c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesVecFlatEqSum
import Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVectorStatement
import Definitions.hex_3f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftTwistLevelFormEqUnitMulClassSum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_9e.hex_cd.Thm_Formalism_MainNotions_OrbitPlaces_classSum
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_39.hex_d7.Thm_PI_Residue_classSum
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LiftClassSumTwist
open GlobalTheory.FlatVecSum GlobalTheory.LiftClassSumPrinc
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.LiftClassSumTwist.classSum_weil {B : Base S T} (hB : B.Good) {ψ : Twist D Circle} (hQ : B.admitted ψ.Q) {ω ω' : PairRep S T}
    (hω : B.IsWeil ψ.chi ω) (hω' : B.IsWeil ψ.chi ω') {I : Type} [Fintype I] (h : I → GA D S)
    (F : Bridge.Gf S → PolF D T.rank S.rank) : B.classSum ω ψ h F = B.classSum ω' ψ h F := by sorry
