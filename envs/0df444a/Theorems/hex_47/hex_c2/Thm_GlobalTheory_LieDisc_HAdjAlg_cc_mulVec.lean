-- Prove2me | Theorems.hex_47.hex_c2.Thm_GlobalTheory_LieDisc_HAdjAlg_cc_mulVec
-- name    : GlobalTheory.LieDisc.HAdjAlg.cc_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:38.125927+00:00
-- url     : https://prove2.me/theorems/47c264e2-b3e8-46de-acc0-275c7f14119a
-- title:
--   HAdj Alg: cc mul Vec
-- statement:
--   The HAdj Alg construction uses the cc mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointProperties.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointProperties.lean#L22-L24

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_14.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc GlobalTheory.LieDisc.HAdjAlg
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieDisc.HAdjAlg.cc_mulVec (A : Matrix (Fin r) (Fin r) E) (y : Fin r → E) :
    (fun b => cc ((A *ᵥ y) b)) = A.map cc *ᵥ fun b => cc (y b) := by sorry
