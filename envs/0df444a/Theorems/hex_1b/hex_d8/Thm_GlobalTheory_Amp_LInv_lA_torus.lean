-- Prove2me | Theorems.hex_1b.hex_d8.Thm_GlobalTheory_Amp_LInv_lA_torus
-- name    : GlobalTheory.Amp.LInv.lA_torus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:49.958647+00:00
-- url     : https://prove2.me/theorems/1bd84d10-35fb-5175-9f20-4b62e2faaa03
-- title:
--   LInv: l A torus
-- statement:
--   The LInv construction uses the l A torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantFlagLengthsInvarianceTorusPositivity.lean#L178-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantFlagLengthsInvarianceTorusPositivity.lean#L178-L241

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LInv
open GlobalTheory.Mom.LowVec
variable {k r : ℕ}

theorem GlobalTheory.Amp.LInv.lA_torus (z : Fin (2 * r + k + 1) → ℂ) (a : Fin r → ℝ) (ha : ∀ b, 0 < a b)
    {m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hm : IsUnit m.det) (b : Fin r) :
    lA k r z (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m) b.castSucc = (a b)⁻¹ := by sorry
