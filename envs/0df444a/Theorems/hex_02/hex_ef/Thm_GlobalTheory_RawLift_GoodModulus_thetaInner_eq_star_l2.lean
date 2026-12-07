-- Prove2me | Theorems.hex_02.hex_ef.Thm_GlobalTheory_RawLift_GoodModulus_thetaInner_eq_star_l2
-- name    : GlobalTheory.RawLift.GoodModulus.thetaInner_eq_star_l2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:50.023039+00:00
-- url     : https://prove2.me/theorems/02ef46d2-6c95-5849-a3ed-ce68a84ef8be
-- title:
--   Good Modulus: theta Inner eq star l2
-- statement:
--   The Good Modulus construction uses the theta Inner eq star l2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaIPEqStarL2.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaIPEqStarL2.lean#L23-L29

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixCoefficientVacuaUnramifiedPlace
import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCartanInvOneOfOnb
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalPreimageOfSupportedAtPlaceStatement
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairFixedVectorLatticeVacuumOffLevelsStatement
import Definitions.hex_3b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDatumCharactersUnramifiedOffLevelsStatement
import Definitions.hex_ab.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalKernelNormSqMulLatticeIndexEqOneStatement
import Definitions.hex_b1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIPEqStarL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.GoodModulus

theorem GlobalTheory.RawLift.GoodModulus.thetaInner_eq_star_l2 {D : D7} {S T' : HSp D} (μ : Measure (WO S T')) (𝓕 : Set (WO S T')) (x y : WO S T' → ℂ) :
    thetaIP μ 𝓕 x y = star (GlobalTheory.AdelicScalar.l2 μ 𝓕 x y) := by sorry
