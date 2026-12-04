-- Prove2me | Theorems.hex_23.hex_69.Thm_GlobalTheory_UnitaryAvg_coeff_colSub_good
-- name    : GlobalTheory.UnitaryAvg.coeff_colSub_good
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:33:06.956782+00:00
-- url     : https://prove2.me/theorems/23699ea3-2180-54b5-8add-ea4b552da552
-- title:
--   Unitary Avg: coeff col Sub good
-- statement:
--   The Unitary Avg construction uses the coeff col Sub good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean#L62-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean#L62-L103

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
open scoped Pointwise
variable {ι : Type} [Fintype ι]
variable {K : Type} [Group K] [MeasurableSpace K] {a d : ℕ}

theorem GlobalTheory.UnitaryAvg.coeff_colSub_good (ρ : K →* (ι → Matrix.unitaryGroup (Fin a) ℂ))
    (hρ : ∀ τ i j, Measurable fun g => (ρ g τ : Matrix (Fin a) (Fin a) ℂ) i j) (P : Pol ι d a) :
    ∀ m, Measurable (fun g => coeff m (colSub (fun τ => (ρ g τ : Matrix (Fin a) (Fin a) ℂ)) P)) ∧
      ∃ C : ℝ, ∀ g, ‖coeff m (colSub (fun τ => (ρ g τ : Matrix (Fin a) (Fin a) ℂ)) P)‖ ≤ C := by sorry
