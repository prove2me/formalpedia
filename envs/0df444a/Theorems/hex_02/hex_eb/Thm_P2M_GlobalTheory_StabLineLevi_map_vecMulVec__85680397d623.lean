-- Prove2me | Theorems.hex_02.hex_eb.Thm_P2M_GlobalTheory_StabLineLevi_map_vecMulVec__85680397d623
-- name    : P2M_GlobalTheory_StabLineLevi_map_vecMulVec__85680397d623
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:45:33.815395+00:00
-- url     : https://prove2.me/theorems/02eb475e-e943-5951-b241-eb6bbe44a8d3
-- title:
--   P2 M Global Theory Stab Line Levi map vec Mul Vec  85680397d623: P2 M Global Theory Stab Line Levi map vec Mul Vec  85680397d623
-- statement:
--   The P2 M Global Theory Stab Line Levi map vec Mul Vec  85680397d623 construction uses the P2 M Global Theory Stab Line Levi map vec Mul Vec  85680397d623 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L26-L28

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {R : Type} [CommRing R] (c : R →+* R) {d k : ℕ}

theorem P2M_GlobalTheory_StabLineLevi_map_vecMulVec__85680397d623 (a : Fin d → R) (b : Fin k → R) :
    (vecMulVec a b).map c = vecMulVec (fun i => c (a i)) (fun i => c (b i)) := by sorry

alias «GlobalTheory».«StabLineLevi».«map_vecMulVec'» := P2M_GlobalTheory_StabLineLevi_map_vecMulVec__85680397d623
