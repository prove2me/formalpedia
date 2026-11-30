-- Prove2me | solution 1 for GlobalTheory.T.cuspForm_gamma1InterGamma0_slash_rat_isZeroAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:26:57.141401+00:00
-- url     : https://prove2.me/submissions/306b2cbe-bb48-4275-95c1-17ecc02603eb

import Mathlib
import Definitions.hex_25.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormGamma1InterGamma0SlashRatIsZeroAt
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormGamma1InterGamma0SlashRatIsZeroAtStatement
import Theorems.hex_33.hex_a9.Thm_GlobalTheory_Hk_cuspForm_slash_rat_isZeroAt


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l : ℕ) (k : ℤ) (g : GL (Fin 2) ℚ), 0 < N → 0 < l → 0 < (g.det : ℚ) → ∀ f : CuspForm (GlobalTheory.Hk.lev N l) k, ∀ c : OnePoint ℝ, IsCusp c (GlobalTheory.Hk.lev N l) → c.IsZeroAt (⇑f ∣[k] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g)) k := by
  first | exact @GlobalTheory.Hk.cuspForm_slash_rat_isZeroAt | exact GlobalTheory.Hk.cuspForm_slash_rat_isZeroAt | (intros; apply GlobalTheory.Hk.cuspForm_slash_rat_isZeroAt <;> assumption)
end _root_.GlobalTheory.T
