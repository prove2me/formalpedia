-- Prove2me | Theorems.hex_25.hex_ab.Thm_GlobalTheory_T_twisted_invariant_small_boxes
-- name    : GlobalTheory.T.twisted_invariant_small_boxes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:54:16.891381+00:00
-- url     : https://prove2.me/theorems/25ab1fa9-62f6-5c0e-a7b8-64e8ca566eb8
-- title:
--   T: twisted invariant small boxes
-- statement:
--   The T construction uses the twisted invariant small boxes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedInvariantSmallBoxesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedInvariantSmallBoxesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_30.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantSmallBoxes
import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_05.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantSmallBoxesStatement
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_invariant_small_boxes : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Multiplicative (Fin n → k)) V) (χ : Multiplicative (Fin n → k) →* ℂˣ) (v : V), v ∈ twKer ρ ⊤ (χ.comp (⊤ : Subgroup (Multiplicative (Fin n → k))).subtype) → ∃ j : ℤ, ∀ j' ≤ j, v ∈ twKer ρ (box k n j') (χ.comp (box k n j').subtype) := by sorry
