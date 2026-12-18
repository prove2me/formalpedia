-- Prove2me | Theorems.hex_0c.hex_fb.Thm_P2M_GlobalTheory_AscFin_BigProj_qX_e__9ea6f383daf5
-- name    : P2M_GlobalTheory_AscFin_BigProj_qX_e__9ea6f383daf5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:53.634582+00:00
-- url     : https://prove2.me/theorems/0cfb1fdb-060e-5eb6-9430-56976494e58a
-- title:
--   P2 M Global Theory Asc Fin Big Proj q X e  9ea6f383daf5: P2 M Global Theory Asc Fin Big Proj q X e  9ea6f383daf5
-- statement:
--   The P2 M Global Theory Asc Fin Big Proj q X e  9ea6f383daf5 construction uses the P2 M Global Theory Asc Fin Big Proj q X e  9ea6f383daf5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeCorePartsMemSelfDualLattice.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeCorePartsMemSelfDualLattice.lean#L56-L56

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedHomLatticeModulusDepthMemShiftStatement
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalMatrixSandwichMemCompletedHomLatticeSelfStatement
import Definitions.hex_47.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeCorePartsMemSelfDualLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ba.hex_0d.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_qX_e__badd3a4c9eac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.BigProj
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)

theorem P2M_GlobalTheory_AscFin_BigProj_qX_e__9ea6f383daf5 : d.qX * d.e' = 0 := by sorry

alias «GlobalTheory».«AscFin».«BigProj».«qX_e'» := P2M_GlobalTheory_AscFin_BigProj_qX_e__9ea6f383daf5
