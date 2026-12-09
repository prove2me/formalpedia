-- Prove2me | Theorems.hex_2c.hex_f6.Thm_GlobalTheory_UnipKill_pow_mem_of_isUStab
-- name    : GlobalTheory.UnipKill.pow_mem_of_isUStab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:44:28.00025+00:00
-- url     : https://prove2.me/theorems/2cf6806a-da7f-5328-8051-92752ed3a16c
-- title:
--   Unip Kill: pow mem of is UStab
-- statement:
--   The Unip Kill construction uses the pow mem of is UStab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PowMemArithmeticSubgroupOfStabilizer.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PowMemArithmeticSubgroupOfStabilizer.lean#L28-L49

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowMemArithmeticSubgroupOfStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
open ReciprocityTheory.ChartRestriction.G.FD NumberField

theorem GlobalTheory.UnipKill.pow_mem_of_isUStab : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (X : Data E N) (g : GL (Fin N) E), IsUStab X.Gm X.Λ g → ∃ k : ℕ, 0 < k ∧ g ^ k ∈ X.Γ := by sorry
