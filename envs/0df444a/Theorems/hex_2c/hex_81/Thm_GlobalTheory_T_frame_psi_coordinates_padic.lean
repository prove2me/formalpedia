-- Prove2me | Theorems.hex_2c.hex_81.Thm_GlobalTheory_T_frame_psi_coordinates_padic
-- name    : GlobalTheory.T.frame_psi_coordinates_padic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:25:46.043804+00:00
-- url     : https://prove2.me/theorems/2c818883-a6df-4219-bc11-eadc3b3fbe55
-- title:
--   T: frame psi coordinates padic
-- statement:
--   The T construction uses the frame psi coordinates padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramePsiCoordinatesPadicStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramePsiCoordinatesPadicStatement.lean#L7-L8

import Mathlib
import Definitions.hex_71.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePsiCoordinatesPadic
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_9f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePsiCoordinatesPadicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frame_psi_coordinates_padic : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (ψ : RL p O Λ →+* RL p O Λ) (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)), IsPsi ψ → (∀ (i : Fin N) (l : Λ), ∃ t : Fin h → ℤ_[p], e (Pi.single i ((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l)) = fun j => ofPadic p O (t j)) → ∀ w, e (fun i => ψ (w i)) = fun j => phiInv p O (e w j) := by sorry
