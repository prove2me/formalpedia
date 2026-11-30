-- Prove2me | Theorems.hex_1d.hex_2d.Thm_GroundTheory_Automorphic_basisCoords_sum
-- name    : GroundTheory.Automorphic.basisCoords_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:13:22.189234+00:00
-- url     : https://prove2.me/theorems/1d2d6d00-913e-5fd1-8a97-3eb6e79b78f2
-- title:
--   Automorphic: basis Coords sum
-- statement:
--   The Automorphic construction uses the basis Coords sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L350-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L350-L358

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

theorem GroundTheory.Automorphic.basisCoords_sum {N : ℕ} (hN : N = Fintype.card ((ι × κ) × IntBasisIdx K))
    {x : Fin N → ι → K ⊗[K] E} (hli : LinearIndependent ℝ fun i => ratEmb b (x i))
    (c : Fin N → ℚ) : basisCoords b hN hli (∑ i, (c i : K) • x i) = c := by sorry
