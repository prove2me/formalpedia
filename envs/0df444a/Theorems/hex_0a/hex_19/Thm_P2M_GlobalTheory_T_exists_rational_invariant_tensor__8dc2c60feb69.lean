-- Prove2me | Theorems.hex_0a.hex_19.Thm_P2M_GlobalTheory_T_exists_rational_invariant_tensor__8dc2c60feb69
-- name    : P2M_GlobalTheory_T_exists_rational_invariant_tensor__8dc2c60feb69
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:03:36.973045+00:00
-- url     : https://prove2.me/theorems/0a193ff3-325a-51c9-a73f-13a622a6cb4a
-- title:
--   P2 M Global Theory T exists rational invariant tensor  8dc2c60feb69: P2 M Global Theory T exists rational invariant tensor  8dc2c60feb69
-- statement:
--   The P2 M Global Theory T exists rational invariant tensor  8dc2c60feb69 construction uses the P2 M Global Theory T exists rational invariant tensor  8dc2c60feb69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalInvariantTensorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRationalInvariantTensorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalInvariantTensor
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_c5.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalInvariantTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_rational_invariant_tensor__8dc2c60feb69 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → SS Γ → ∃ (m : ℕ) (d : Fin m → ℕ) (t : TIdx ι d → ℚ), (∀ g ∈ Γ, act d (fun k => ((t k : ℚ) : ℂ)) g = (fun k => ((t k : ℚ) : ℂ))) ∧ ∀ f, IsInv Γ f → ∃ P : MvPolynomial (TIdx ι d) ℂ, ∀ y : Matrix ι ι ℂ, evC f y = MvPolynomial.eval (act d (fun k => ((t k : ℚ) : ℂ)) y) P := by sorry

alias «GlobalTheory».«T».«exists_rational_invariant_tensor'» := P2M_GlobalTheory_T_exists_rational_invariant_tensor__8dc2c60feb69
