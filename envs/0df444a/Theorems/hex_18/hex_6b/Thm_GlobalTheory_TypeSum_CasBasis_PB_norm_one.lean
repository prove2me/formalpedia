-- Prove2me | Theorems.hex_18.hex_6b.Thm_GlobalTheory_TypeSum_CasBasis_PB_norm_one
-- name    : GlobalTheory.TypeSum.CasBasis.PB.norm_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:50.144327+00:00
-- url     : https://prove2.me/theorems/186ba680-a044-5773-829f-7cafe110a416
-- title:
--   PB: norm one
-- statement:
--   The PB construction uses the norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean#L42-L56

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.PB
variable {n : ℕ}

theorem GlobalTheory.TypeSum.CasBasis.PB.norm_one {a b : Fin n} (hab : a < b) : ∀ X ∈ f (a, b), B X X = 1 := by sorry
