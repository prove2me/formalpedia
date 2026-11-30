-- Prove2me | Theorems.hex_40.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Num_HhGraded_single_mem_annSub
-- name    : GlobalTheory.CompanionTheory.Ar.Num.HhGraded.single_mem_annSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:54:56.031363+00:00
-- url     : https://prove2.me/theorems/40d1ef38-2d10-552b-93f8-19dffc239927
-- title:
--   Hh Graded: single mem ann Sub
-- statement:
--   The Hh Graded construction uses the single mem ann Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualLatticeCoordinateGenerator.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualLatticeCoordinateGenerator.lean#L16-L21

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_b1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeCoordinateGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HhGraded
open GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.HhGraded.single_mem_annSub {Ω : Type} [Field Ω] {n k : ℕ} (j : Fin n) (hj : k ≤ (j : ℕ)) :
    (Pi.single j 1 : Fin n → Ω) ∈ annSub Ω n k := by sorry
