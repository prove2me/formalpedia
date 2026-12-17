-- Prove2me | Theorems.hex_46.hex_d2.Thm_GlobalTheory_SwapTrue_rename_swapPol
-- name    : GlobalTheory.SwapTrue.rename_swapPol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:37:54.193788+00:00
-- url     : https://prove2.me/theorems/46d27ea3-2792-5d2d-94ca-9134628208d9
-- title:
--   Swap True: rename swap Pol
-- statement:
--   The Swap True construction uses the rename swap Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousLinPow.lean#L62-L77

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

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
open MvPolynomial GlobalTheory.ArInt GlobalTheory.CovTest
open GlobalTheory GlobalTheory.SwapTrue
variable {ι : Type} {N j : ℕ}
open Classical

theorem GlobalTheory.SwapTrue.rename_swapPol {κ ι : Type} [Fintype κ] [Fintype ι] (e : κ ≃ ι) (G : ℕ → ℤ → ℤ → MvPolynomial (Fin 3) ℝ)
    (D : ℕ) (x y : κ) (n : ι → ℤ) :
    rename e (swapPol G D x y fun z => n (e z)) = swapPol G D (e x) (e y) n := by sorry
