-- Prove2me | Theorems.hex_08.hex_ce.Thm_GlobalTheory_T_capelliProduct_levelZeroPairing_norm_le
-- name    : GlobalTheory.T.capelliProduct_levelZeroPairing_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:26:05.025696+00:00
-- url     : https://prove2.me/theorems/08ce53fd-a4c6-5b4f-bf93-18f1f58c01f9
-- title:
--   T: capelli Product level Zero Pairing norm le
-- statement:
--   The T construction uses the capelli Product level Zero Pairing norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliProductLevelZeroPairingNormLeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliProductLevelZeroPairingNormLeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ab.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliProductLevelZeroPairingNormLe
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_52.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliProductLevelZeroPairingNormLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.capelliProduct_levelZeroPairing_norm_le : ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (s : ℂ) (w : List (Bool × ℝ)) (A : ℝ), B.AB k r ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Z : B.Mat k r → (Wq →L[ℂ] Wp)) (c c' : ℝ), B.CkOn ⊤ (B.GV k r) X → B.CCle A (5 + w.length * (2 * r + k + 1)) X c → B.CCle A 5 Z c' → ‖B.beta Bs (List.foldr (fun (a : Bool × ℝ) G => s • Q.CV k r (a.2 : ℂ) G) (X) w) Z‖ ≤ C * c * c' := by sorry
