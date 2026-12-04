-- Prove2me | Theorems.hex_22.hex_4e.Thm_GlobalTheory_TransportBack_map_mul_gen
-- name    : GlobalTheory.TransportBack.map_mul_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:43:19.176112+00:00
-- url     : https://prove2.me/theorems/224e5bb4-ff50-566e-a64c-7dc047cdeb10
-- title:
--   Transport Back: map mul gen
-- statement:
--   The Transport Back construction uses the map mul gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdelicSkewHermitianCorrectionOfLocalSoluti.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdelicSkewHermitianCorrectionOfLocalSoluti.lean#L13-L16

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_62.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSkewHermitianCorrectionOfLocalSoluti
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.TransportBack
open Matrix

theorem GlobalTheory.TransportBack.map_mul_gen {R S Fh : Type*} [CommRing R] [CommRing S] [FunLike Fh R S]
    [NonUnitalRingHomClass Fh R S] (f : Fh) {m k p : Type*} [Fintype k]
    (X : Matrix m k R) (Y : Matrix k p R) : (X * Y).map f = X.map f * Y.map f := by sorry
