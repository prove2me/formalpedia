-- Prove2me | Theorems.hex_35.hex_77.Thm_GroundTheory_Automorphic_eq_sum_basisCoords
-- name    : GroundTheory.Automorphic.eq_sum_basisCoords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:50.396746+00:00
-- url     : https://prove2.me/theorems/3577e3f3-5b6d-533a-9702-c20541e8d77e
-- title:
--   Automorphic: eq sum basis Coords
-- statement:
--   The Automorphic construction uses the eq sum basis Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L341-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L341-L347

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
omit [Algebra.IsQuadraticExtension K E] [DecidableEq ι] [DecidableEq κ]

theorem GroundTheory.Automorphic.eq_sum_basisCoords {N : ℕ} (hN : N = Fintype.card ((ι × κ) × IntBasisIdx K))
    {x : Fin N → ι → K ⊗[K] E} (hli : LinearIndependent ℝ fun i => ratEmb b (x i))
    (y : ι → K ⊗[K] E) : y = ∑ i, (basisCoords b hN hli y i : K) • x i := by sorry
