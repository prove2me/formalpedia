-- Prove2me | Theorems.hex_45.hex_c9.Thm_GlobalTheory_T_hopf_order_ideals_eq_top
-- name    : GlobalTheory.T.hopf_order_ideals_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:03:43.583832+00:00
-- url     : https://prove2.me/theorems/45c9cb50-09a1-4260-94ed-e9c4e8b1e33c
-- title:
--   T: hopf order ideals eq top
-- statement:
--   The T construction uses the hopf order ideals eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderIdealsEqTopStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderIdealsEqTopStatement.lean#L9-L10

import Mathlib
import Definitions.hex_7b.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderIdealsEqTop
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_9b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderIdealsEqTopStatement
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_CompanionTheory_Relay_hopf_order_ideals_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hopf_order_ideals_eq_top : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (K : Submodule F N) (t : N), t ∉ K → GenAF p AA.carrier K.toAddSubgroup → ∀ χ : MulChar F R, idealX AA.carrier K t χ = ⊤ → ∃ τ : MulChar F R, IsFund p τ ∧ idealD p AA.carrier K t τ = ⊤ := by sorry
