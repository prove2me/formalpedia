-- Prove2me | Theorems.hex_2c.hex_a6.Thm_GlobalTheory_AltLowDeg_sum_fin_le_sum_of_injective
-- name    : GlobalTheory.AltLowDeg.sum_fin_le_sum_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:15:17.33449+00:00
-- url     : https://prove2.me/theorems/2ca68c79-4576-5d94-bb5e-046ef1eddb18
-- title:
--   Alt Low Deg: sum fin le sum of injective
-- statement:
--   The Alt Low Deg construction uses the sum fin le sum of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingFunctionalLowDegree.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingFunctionalLowDegree.lean#L27-L32

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegree
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.AltLowDeg

theorem GlobalTheory.AltLowDeg.sum_fin_le_sum_of_injective {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) :
    ∑ i : Fin n, (i : ℕ) ≤ ∑ i, f i := by sorry
