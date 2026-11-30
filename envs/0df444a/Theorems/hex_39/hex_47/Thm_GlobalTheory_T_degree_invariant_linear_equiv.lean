-- Prove2me | Theorems.hex_39.hex_47.Thm_GlobalTheory_T_degree_invariant_linear_equiv
-- name    : GlobalTheory.T.degree_invariant_linear_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:34.520135+00:00
-- url     : https://prove2.me/theorems/3947b236-d51f-4c0d-a462-7d54ce278e45
-- title:
--   T: degree invariant linear equiv
-- statement:
--   The T construction uses the degree invariant linear equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DegreeInvariantLinearEquivStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DegreeInvariantLinearEquivStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquiv
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_83.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.degree_invariant_linear_equiv : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (L : C.I → AddSubgroup V) (L' : C.I → AddSubgroup V') (e : V ≃ₗ[K] V'), IsBun C L → (∀ i x, x ∈ L i ↔ e x ∈ L' i) → IsBun C L' ∧ deg C L' = deg C L := by sorry
