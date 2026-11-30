-- Prove2me | Theorems.hex_33.hex_a9.Thm_GlobalTheory_Hk_cuspForm_slash_rat_isZeroAt
-- name    : GlobalTheory.Hk.cuspForm_slash_rat_isZeroAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:32.996739+00:00
-- url     : https://prove2.me/theorems/33a97f90-1af5-5119-8f6b-15cfa7877252
-- title:
--   Hk: cusp Form slash rat is Zero At
-- statement:
--   The Hk construction uses the cusp Form slash rat is Zero At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormGamma1InterGamma0SlashRatIsZeroAt.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormGamma1InterGamma0SlashRatIsZeroAt.lean#L21-L32

import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_25.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormGamma1InterGamma0SlashRatIsZeroAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.cuspForm_slash_rat_isZeroAt : ∀ (N l : ℕ) (k : ℤ) (g : GL (Fin 2) ℚ), 0 < N → 0 < l →
    0 < (g.det : ℚ) → ∀ f : CuspForm (GlobalTheory.Hk.lev N l) k, ∀ c : OnePoint ℝ,
    IsCusp c (GlobalTheory.Hk.lev N l) →
    c.IsZeroAt (⇑f ∣[k] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g)) k := by sorry
