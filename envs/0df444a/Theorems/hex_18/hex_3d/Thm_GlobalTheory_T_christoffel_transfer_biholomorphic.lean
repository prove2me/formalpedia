-- Prove2me | Theorems.hex_18.hex_3d.Thm_GlobalTheory_T_christoffel_transfer_biholomorphic
-- name    : GlobalTheory.T.christoffel_transfer_biholomorphic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:38:31.414463+00:00
-- url     : https://prove2.me/theorems/183d5a67-27a6-58df-bd55-db49c1deeab5
-- title:
--   T: christoffel transfer biholomorphic
-- statement:
--   The T construction uses the christoffel transfer biholomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChristoffelTransferBiholomorphicStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChristoffelTransferBiholomorphicStatement.lean#L8-L9

import Mathlib
import Definitions.hex_db.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChristoffelTransferBiholomorphic
import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_d9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChristoffelTransferBiholomorphicStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.christoffel_transfer_biholomorphic : ∀ (d : ℕ) (U U' : Set (ReciprocityTheory.L2DbarEstimates.V d)) (τ : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d) (b b' : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ), IsOpen U → IsOpen U' → DifferentiableOn ℂ τ U → Set.MapsTo τ U U' → (∀ n, ContDiffOn ℝ ∞ (GlobalTheory.ChernReg.jet b' n) (U' ×ˢ (Set.univ : Set (ReciprocityTheory.L2DbarEstimates.V d)))) → (∀ z ∈ U, ∀ ξ : ReciprocityTheory.L2DbarEstimates.V d, fderiv ℂ τ z (GlobalTheory.ChernReg.christoffel b z ξ) = GlobalTheory.ChernReg.christoffel b' (τ z) (fderiv ℂ τ z ξ) + fderiv ℂ (fderiv ℂ τ) z ξ ξ) → ∀ (n : ℕ), ∀ q ∈ U ×ˢ (Set.univ : Set (ReciprocityTheory.L2DbarEstimates.V d)), (GlobalTheory.ChernReg.holSpray b)^[n] (τ ∘ Prod.fst) q = GlobalTheory.ChernReg.jet b' n (τ q.1, fderiv ℂ τ q.1 q.2) := by sorry
