-- Prove2me | Theorems.hex_43.hex_9e.Thm_GlobalTheory_Mem_R3_LiftBrg_SplitTie_chi_loc_lift
-- name    : GlobalTheory.Mem.R3.LiftBrg.SplitTie.chi_loc_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:39:15.74461+00:00
-- url     : https://prove2.me/theorems/439e239c-0d4c-5d6b-98e4-d7c1d9ab5e2a
-- title:
--   Split Tie: chi loc lift
-- statement:
--   The Split Tie construction uses the chi loc lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitHeckeOperatorsLiftsDoubleCoset.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitHeckeOperatorsLiftsDoubleCoset.lean#L66-L71

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_9a.hex_6f.Def_Formalism_LocalToGlobal_Columns_MtHeckeSum
import Definitions.hex_cd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdelicUnitaryConjIntegralFrameStatement
import Definitions.hex_a3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceSupportLevelStandardCoordinatesStatement
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftFormLevelSplitsAtOffLevelSplitPlaceStatement
import Definitions.hex_0f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameTransportEtaIsHeckeElementLiftsStatement
import Definitions.hex_1b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelTypeTrivialSplitPlaceSupportStatement
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitHeckeOperatorsLiftsDoubleCoset
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_38.hex_40.Thm_Formalism_L2_Pj_isLoc
import Theorems.hex_7d.hex_00.Thm_GlobalTheory_Mem_R3_LiftBrg_SplitChi_chi_loc_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.SplitTie
open GlobalTheory.Mem.R3.LiftBrg

theorem GlobalTheory.Mem.R3.LiftBrg.SplitTie.chi_loc_lift (X : Stages) {px : PreX X.B.toPre} (I : Col2.ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι)
    (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (hI : I.Ok) (hV : ValsIn I) (hL : LevOf X I U L) (cV : ∀ i, CoefA (Vc X.toD7 i))
    (i : Fin X.toD7.R.m) (t : TupU I U) (x : (famR X I hX U Xg tr).A.ok t × ℕ)
    (j : (envL X I hX U Xg tr L cV i t).lev.J) (hj : (envL X I hX U Xg tr L cV i t).isLoc x j) :
    (envL X I hX U Xg tr L cV i t).lev.χ j = 1 := by sorry
