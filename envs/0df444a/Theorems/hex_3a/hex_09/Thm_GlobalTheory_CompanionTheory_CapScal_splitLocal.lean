-- Prove2me | Theorems.hex_3a.hex_09.Thm_GlobalTheory_CompanionTheory_CapScal_splitLocal
-- name    : GlobalTheory.CompanionTheory.CapScal.splitLocal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:36:13.311175+00:00
-- url     : https://prove2.me/theorems/3a09b1f0-ff35-5bdb-9130-a573d66880db
-- title:
--   Cap Scal: split Local
-- statement:
--   The Cap Scal construction uses the split Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L239-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L239-L287

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial

theorem GlobalTheory.CompanionTheory.CapScal.splitLocal : ∀ (A : Type) [CommRing A] [IsLocalRing A] (κ : Type) [DecidableEq κ] (ℓ : κ → A) (J : Finset ℕ)
    (Q : ℕ → A[X]) (S : Finset κ), (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit (ℓ a - ℓ b)) → (∀ j ∈ J, (Q j).Monic) →
    ∏ j ∈ J, Q j = ∏ a ∈ S, (X + C (ℓ a)) →
    ∃ π : κ → ℕ, (∀ a ∈ S, π a ∈ J) ∧ ∀ j ∈ J, Q j = ∏ a ∈ S.filter (fun a => π a = j), (X + C (ℓ a)) := by sorry
