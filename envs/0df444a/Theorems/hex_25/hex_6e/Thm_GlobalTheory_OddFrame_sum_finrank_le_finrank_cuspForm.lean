-- Prove2me | Theorems.hex_25.hex_6e.Thm_GlobalTheory_OddFrame_sum_finrank_le_finrank_cuspForm
-- name    : GlobalTheory.OddFrame.sum_finrank_le_finrank_cuspForm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:58:03.400517+00:00
-- url     : https://prove2.me/theorems/256e3294-1913-46b5-b4bf-87246a854ba8
-- title:
--   Odd Frame: sum finrank le finrank cusp Form
-- statement:
--   The Odd Frame construction uses the sum finrank le finrank cusp Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumFinrankLevelOneLeFinrankCuspFormOfFrame.lean#L16-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumFinrankLevelOneLeFinrankCuspFormOfFrame.lean#L16-L60

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumFinrankLevelOneLeFinrankCuspFormOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.sum_finrank_le_finrank_cuspForm (Γ : Subgroup SL(2, ℤ)) (r : ℕ) (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ)
    (F : Fin r → ℍ → ℂ) (k : ℤ) (hΓ : Γ.FiniteIndex) (hfin : FiniteDimensional ℂ (CuspForm Γ k))
    (hF : ∀ j, IsCF Γ (w j) (F j)) (hdet : ∀ τ, (evM s w F τ).det ≠ 0) :
    ∑ j, Module.finrank ℂ (ModularForm 𝒮ℒ (k - w j)) ≤ Module.finrank ℂ (CuspForm Γ k) := by sorry
