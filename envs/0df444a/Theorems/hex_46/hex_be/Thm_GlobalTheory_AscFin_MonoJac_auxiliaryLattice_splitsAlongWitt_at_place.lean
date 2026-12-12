-- Prove2me | Theorems.hex_46.hex_be.Thm_GlobalTheory_AscFin_MonoJac_auxiliaryLattice_splitsAlongWitt_at_place
-- name    : GlobalTheory.AscFin.MonoJac.auxiliaryLattice_splitsAlongWitt_at_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:29:00.17315+00:00
-- url     : https://prove2.me/theorems/46bea915-2c6b-5f4f-8e1f-507d6b6363ae
-- title:
--   Mono Jac: auxiliary Lattice splits Along Witt at place
-- statement:
--   The Mono Jac construction uses the auxiliary Lattice splits Along Witt at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiVertexLatticeSplitsAlongWittAtPlace.lean#L124-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiVertexLatticeSplitsAlongWittAtPlace.lean#L124-L186

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_53.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiVertexLatticeSplitsAlongWittAtPlace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_64.Thm_GlobalTheory_SeeSaw_SplitLat_colMul_rat
import Theorems.hex_eb.hex_63.Thm_GlobalTheory_SeeSaw_SplitLat_colProj_mulVec
import Theorems.hex_ea.hex_f0.Thm_GlobalTheory_SeeSaw_SplitLat_mulVec_eq_sum_colMul
import Theorems.hex_5a.hex_49.Thm_GlobalTheory_SeeSaw_SplitLat_rat_mulVec_mem_latV
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.MonoJac
variable {D : D7}
open GlobalTheory.SeeSaw.SplitLat (colProj colProj_mulVec colMul_rat rat_mulVec_mem_latV mulVec_eq_sum_colMul)
open GlobalTheory.SeeSaw.SplitLat (colProj)
open GlobalTheory.SeeSaw.SplitLat (colProj)

theorem GlobalTheory.AscFin.MonoJac.auxiliaryLattice_splitsAlongWitt_at_place {A B : HSp D} {c ρ : ℕ} (t : HermitianOrthogonalExtensionData A B c (-1)) (d : HypDec B A ρ) (hc : c = 2 * ρ)
    (hh : IsAuxiliaryVectorWittDec t d) (hi : d.i₀ = frameMat B A t.ι) (Λ : Submodule (𝓞 D.host.E) (Fin A.rank → D.host.E))
    (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) (v : GlobalTheory.FinPl.Pl D) : MonoAt d (t.lat Λ 𝔟) Λ v := by sorry
