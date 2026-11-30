-- Prove2me | Theorems.hex_43.hex_76.Thm_GlobalTheory_K5_PDiv_pdiv
-- name    : GlobalTheory.K5.PDiv.pdiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:18.47866+00:00
-- url     : https://prove2.me/theorems/437622c6-5234-4ea6-8933-8ffdbdc77c9d
-- title:
--   PDiv: pdiv
-- statement:
--   The PDiv construction uses the pdiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntPrimeDivRootOfUnitySubOnePow.lean#L27-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntPrimeDivRootOfUnitySubOnePow.lean#L27-L51

import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_6c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.PDiv
open Polynomial

theorem GlobalTheory.K5.PDiv.pdiv : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], ∀ (T : Tower p Ω) (j s : ℕ), 1 ≤ j → s ≤ Nat.totient (p ^ j) → IsInt p ((p : Ω) / (T.ζ j - 1) ^ s) := by sorry
