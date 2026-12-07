-- Prove2me | Theorems.hex_40.hex_3d.Thm_PositivityTheory_ThKF0_rat_det_ne_zero_of_hasSig
-- name    : PositivityTheory.ThKF0.rat_det_ne_zero_of_hasSig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:17.728068+00:00
-- url     : https://prove2.me/theorems/403dd0c7-3b19-5c60-8fd2-46e2984837e4
-- title:
--   Th KF0: rat det ne zero of has Sig
-- statement:
--   The Th KF0 construction uses the rat det ne zero of has Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaSumInvariantRationalUnitary.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaSumInvariantRationalUnitary.lean#L11-L23

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6c.hex_c6.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepRationalDarbouxFixesThetaDistribution
import Definitions.hex_ff.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaSumInvariantRationalUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
noncomputable section
open PositivityTheory PositivityTheory.ThKF0

theorem PositivityTheory.ThKF0.rat_det_ne_zero_of_hasSig {n r s : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : HasSig M r s) : M.det ≠ 0 := by sorry
