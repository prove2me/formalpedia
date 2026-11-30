-- Prove2me | Theorems.hex_0e.hex_1b.Thm_GlobalTheory_T_sub_degree_mono_injective_hom
-- name    : GlobalTheory.T.sub_degree_mono_injective_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:04.526151+00:00
-- url     : https://prove2.me/theorems/0e1bbb94-b73a-5a7c-8323-f5522f95a615
-- title:
--   T: sub degree mono injective hom
-- statement:
--   The T construction uses the sub degree mono injective hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SubDegreeMonoInjectiveHomStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SubDegreeMonoInjectiveHomStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2c.hex_24.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeMonoInjectiveHom
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_4d.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeMonoInjectiveHomStatement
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

theorem GlobalTheory.T.sub_degree_mono_injective_hom : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (L : C.I → AddSubgroup V) (L' : C.I → AddSubgroup V') (f : V →ₗ[K] V') (W : Submodule K V), IsBun C L → IsBun C L' → Function.Injective f → IsHom C L L' f → subDeg C L W ≤ subDeg C L' (W.map f) := by sorry
