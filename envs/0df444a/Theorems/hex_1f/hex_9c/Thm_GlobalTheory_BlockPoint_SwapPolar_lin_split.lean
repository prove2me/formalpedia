-- Prove2me | Theorems.hex_1f.hex_9c.Thm_GlobalTheory_BlockPoint_SwapPolar_lin_split
-- name    : GlobalTheory.BlockPoint.SwapPolar.lin_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:52:10.945475+00:00
-- url     : https://prove2.me/theorems/1f9c24bd-c71f-5139-954b-4b592c185ab6
-- title:
--   Swap Polar: lin split
-- statement:
--   The Swap Polar construction uses the lin split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialIdentity.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialIdentity.lean#L16-L24

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_22.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentity
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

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
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SwapPolar
variable {κ : Type} [Fintype κ]

theorem GlobalTheory.BlockPoint.SwapPolar.lin_split {x y : κ} (hxy : x ≠ y) (n r : κ → ℝ) (hrx : r x = 0) (hry : r y = 0)
    (hr : ∀ z, z ≠ x → z ≠ y → r z = n z) :
    lin n = C (n x) * X x + C (n y) * X y + lin r := by sorry
