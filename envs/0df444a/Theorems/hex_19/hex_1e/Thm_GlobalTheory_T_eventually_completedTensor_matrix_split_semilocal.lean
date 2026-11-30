-- Prove2me | Theorems.hex_19.hex_1e.Thm_GlobalTheory_T_eventually_completedTensor_matrix_split_semilocal
-- name    : GlobalTheory.T.eventually_completedTensor_matrix_split_semilocal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:16:23.84554+00:00
-- url     : https://prove2.me/theorems/191e0600-04be-4439-8e77-2cf92c9f8448
-- title:
--   T: eventually completed Tensor matrix split semilocal
-- statement:
--   The T construction uses the eventually completed Tensor matrix split semilocal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyCompletedTensorMatrixSplitSemilocalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyCompletedTensorMatrixSplitSemilocalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_33.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocal
import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocalStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eventually_completedTensor_matrix_split_semilocal : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (γ : G.C), (minpoly G.F γ).natDegree = G.n → (minpoly G.F γ).Separable → ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∃ (K : Type) (_ : CommRing K) (R : Subring K) (Φ : Matrix (Fin G.n) (Fin G.n) K ≃+* Qv v ⊗[ℚ] G.C), Set.Finite {I : Ideal R | I.IsMaximal} ∧ (∀ a : Qv v ⊗[ℚ] G.C, IsIntV G v a ↔ ∀ i j, Φ.symm a i j ∈ R) ∧ ∃ Q : Polynomial R, Q.Separable ∧ Q.map R.subtype = (Φ.symm ((1 : Qv v) ⊗ₜ[ℚ] γ)).charpoly := by sorry
