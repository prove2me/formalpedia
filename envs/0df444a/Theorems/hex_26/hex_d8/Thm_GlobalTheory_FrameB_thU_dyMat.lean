-- Prove2me | Theorems.hex_26.hex_d8.Thm_GlobalTheory_FrameB_thU_dyMat
-- name    : GlobalTheory.FrameB.thU_dyMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:49:16.871986+00:00
-- url     : https://prove2.me/theorems/26d8cc4a-acc4-554b-b0f5-b58da13dc7ec
-- title:
--   Frame B: th U dy Mat
-- statement:
--   The Frame B construction uses the th U dy Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L81-L85

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_13.hex_29.Thm_SumOrbCW_NN_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
variable (U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)

theorem GlobalTheory.FrameB.thU_dyMat (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (dyMat X Kc j v s).map (thU X Kc j U) =
      (dMat X Kc j v s * (U v s).map (cD X Kc j) * yMat X Kc j v s).submatrix id (Fin.castLE (NN_le X j)) := by sorry
