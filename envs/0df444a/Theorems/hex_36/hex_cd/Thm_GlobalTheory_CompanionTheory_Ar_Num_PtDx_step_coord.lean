-- Prove2me | Theorems.hex_36.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_step_coord
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtDx.step_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:34:35.935139+00:00
-- url     : https://prove2.me/theorems/36cd3a00-4346-507e-a369-9e6c11221e96
-- title:
--   Pt Dx: step coord
-- statement:
--   The Pt Dx construction uses the step coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean#L113-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean#L113-L122

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Num.PtDx.step_coord (i : Fin n) (a : F) (k : Fin n → F)
    (hk : k ∈ flagSub (Pi.basisFun F (Fin n)) (i : ℕ)) :
    (∀ j : Fin n, (i : ℕ) + 1 ≤ (j : ℕ) → (a • Pi.basisFun F (Fin n) i + k) j = 0) ∧
      (a • Pi.basisFun F (Fin n) i + k) i = a := by sorry
