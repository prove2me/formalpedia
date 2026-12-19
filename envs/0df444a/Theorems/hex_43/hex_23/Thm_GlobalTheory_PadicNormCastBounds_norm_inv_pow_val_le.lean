-- Prove2me | Theorems.hex_43.hex_23.Thm_GlobalTheory_PadicNormCastBounds_norm_inv_pow_val_le
-- name    : GlobalTheory.PadicNormCastBounds.norm_inv_pow_val_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:42:10.068508+00:00
-- url     : https://prove2.me/theorems/4323949e-af85-5bb5-a32e-b3cb4671bee1
-- title:
--   Padic Norm Cast Bounds: norm inv pow val le
-- statement:
--   The Padic Norm Cast Bounds construction uses the norm inv pow val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastOfCoprime.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastOfCoprime.lean#L30-L43

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_7f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastOfCoprime
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicNormCastBounds
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.PadicNormCastBounds.norm_inv_pow_val_le (r e : ℕ) (u : (ZMod (l ^ r))ˣ) :
    ‖((((u : ZMod (l ^ r)).val : ℕ) : PadicAlgCl l) ^ e)⁻¹‖ ≤ 1 := by sorry
