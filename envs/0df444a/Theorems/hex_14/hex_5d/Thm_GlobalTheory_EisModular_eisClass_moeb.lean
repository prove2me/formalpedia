-- Prove2me | Theorems.hex_14.hex_5d.Thm_GlobalTheory_EisModular_eisClass_moeb
-- name    : GlobalTheory.EisModular.eisClass_moeb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:26:21.086112+00:00
-- url     : https://prove2.me/theorems/145dec41-5f10-5300-8869-df8ebe863f69
-- title:
--   Eis Modular: eis Class moeb
-- statement:
--   The Eis Modular construction uses the eis Class moeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualIffLatM.lean#L190-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualIffLatM.lean#L190-L197

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualIffLatM
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open NumberField Complex GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.RealMult GlobalTheory.LatJet
open GlobalTheory GlobalTheory.EisModular
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.EisModular.eisClass_moeb [IsTotallyReal F] {𝔞 𝔟 : Frac F} {a b c d : F} (h : InModularGroup 𝔞 𝔟 a b c d)
    {z : Emb F → ℂ} (hz : z ∈ halfSpace F) {k : ℕ} (hk : Even k) (σ : ℂ) (x : Quotient (latRel 𝔞 𝔟)) :
    eisClass 𝔞 𝔟 k σ (moeb a b c d z) x =
      (∏ τ, den c d z τ) ^ k * ((‖∏ τ, den c d z τ‖ : ℝ) : ℂ) ^ (2 * σ) * eisClass 𝔞 𝔟 k σ z (clsEquiv h x) := by sorry
