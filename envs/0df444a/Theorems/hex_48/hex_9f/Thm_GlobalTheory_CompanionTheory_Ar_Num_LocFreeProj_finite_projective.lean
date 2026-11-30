-- Prove2me | Theorems.hex_48.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_finite_projective
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.finite_projective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:46:51.422984+00:00
-- url     : https://prove2.me/theorems/489fc783-af28-58db-8afe-4ca97f0ddde2
-- title:
--   Loc Free Proj: finite projective
-- statement:
--   The Loc Free Proj construction uses the finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeFiniteProjectiveBaseChange.lean#L131-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeFiniteProjectiveBaseChange.lean#L131-L142

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj
open GlobalTheory.CompanionTheory.Ar.Num TensorProduct
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {R : Subalgebra o Ω}
  {E : Type*} [AddCommGroup E] [Module Ω E]
variable {ι : Type*} [Fintype ι] {L : Submodule R E} (φ : ι → Module.Dual Ω E) (v : ι → L)
  (hφ : ∀ i, ∀ e ∈ L, φ i e ∈ R) (hv : ∀ e, ∑ i, φ i e • (v i : E) = e)
include hφ hv

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.finite_projective : Module.Finite R L ∧ Module.Projective R L := by sorry
