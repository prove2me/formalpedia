-- Prove2me | Theorems.hex_43.hex_66.Thm_P2M_GlobalTheory_JOrbit_exists_smul_of_E__E__869ec26eab5d
-- name    : P2M_GlobalTheory_JOrbit_exists_smul_of_E__E__869ec26eab5d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:33.819631+00:00
-- url     : https://prove2.me/theorems/4366d050-4a73-42d7-ad74-3a354ec4cf89
-- title:
--   P2 M Global Theory JOrbit exists smul of E  E  869ec26eab5d: P2 M Global Theory JOrbit exists smul of E  E  869ec26eab5d
-- statement:
--   The P2 M Global Theory JOrbit exists smul of E  E  869ec26eab5d construction uses the P2 M Global Theory JOrbit exists smul of E  E  869ec26eab5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JInvariantEqualSl2Orbit.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JInvariantEqualSl2Orbit.lean#L84-L95

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2Orbit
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
open GlobalTheory GlobalTheory.JOrbit
open GroundTheory.Global.Elliptic

theorem P2M_GlobalTheory_JOrbit_exists_smul_of_E__E__869ec26eab5d :
    ∀ τ σ : ℍ, E₄ τ ^ 3 * E₆ σ ^ 2 = E₆ τ ^ 2 * E₄ σ ^ 3 → ∃ γ : SL(2, ℤ), τ = γ • σ := by sorry

alias «GlobalTheory».«JOrbit».«exists_smul_of_E₄_E₆» := P2M_GlobalTheory_JOrbit_exists_smul_of_E__E__869ec26eab5d
