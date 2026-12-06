-- Prove2me | Theorems.hex_2a.hex_41.Thm_GlobalTheory_Core_Rk_GlobMove_descend_mul_right
-- name    : GlobalTheory.Core.Rk.GlobMove.descend_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:50:37.137479+00:00
-- url     : https://prove2.me/theorems/2a415025-7f69-5b4c-bc8d-827eca35bbfb
-- title:
--   Glob Move: descend mul right
-- statement:
--   The Glob Move construction uses the descend mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GlobalDoublingZetaFormSelfDualLatticeTransfer.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GlobalDoublingZetaFormSelfDualLatticeTransfer.lean#L37-L44

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_e0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLatticeHeightSelfDualLatticesEqConjStatement
import Definitions.hex_46.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepPreservesFockDegreeOfCommuteCartanStatement
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormsArchimedeanKFiniteRightTranslateFiniteAStatement
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionScalarProductPreservedIsometry
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GlobalDoublingZetaFormSelfDualLatticeTransfer
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.GlobMove
variable {D : D7}

theorem GlobalTheory.Core.Rk.GlobMove.descend_mul_right {V : HSp D} {φ : GA D V → ℂ} (hφ : AutomorphicL2Unitary.LeftInv (GQ V) φ) (y : GA D V) :
    AutomorphicL2Unitary.descend (GQ V) (fun x => φ (x * y)) = AutomorphicL2Unitary.descend (GQ V) φ ∘ AutomorphicL2Unitary.rmul (GQ V) y := by sorry
