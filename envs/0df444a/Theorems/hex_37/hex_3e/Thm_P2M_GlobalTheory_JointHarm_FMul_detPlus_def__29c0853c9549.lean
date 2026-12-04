-- Prove2me | Theorems.hex_37.hex_3e.Thm_P2M_GlobalTheory_JointHarm_FMul_detPlus_def__29c0853c9549
-- name    : P2M_GlobalTheory_JointHarm_FMul_detPlus_def__29c0853c9549
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:46:29.555132+00:00
-- url     : https://prove2.me/theorems/373e5f78-5418-588f-93ab-ffdeeeb7a9df
-- title:
--   P2 M Global Theory Joint Harm FMul det Plus def  29c0853c9549: P2 M Global Theory Joint Harm FMul det Plus def  29c0853c9549
-- statement:
--   The P2 M Global Theory Joint Harm FMul det Plus def  29c0853c9549 construction uses the P2 M Global Theory Joint Harm FMul det Plus def  29c0853c9549 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockPolynomialActionOneMulAdjoint.lean#L152-L153

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.FMul
open MvPolynomial Matrix Formalism.L2.DIV
variable {m n : ℕ}

theorem P2M_GlobalTheory_JointHarm_FMul_detPlus_def__29c0853c9549 (ε : Fin m → Bool) (k : Matrix (Fin m) (Fin m) ℂ) :
    detP ε k = (blk (Formalism.REAL.Jm ε) k).det := by sorry

alias «GlobalTheory».«JointHarm».«FMul».«detPlus_def₂» := P2M_GlobalTheory_JointHarm_FMul_detPlus_def__29c0853c9549
