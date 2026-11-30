-- Prove2me | Theorems.hex_13.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Crv_degree_eq_sum_eigen
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.degree_eq_sum_eigen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:43:05.395457+00:00
-- url     : https://prove2.me/theorems/138037f6-936f-4438-a990-6bf76e09e251
-- title:
--   Crv: degree eq sum eigen
-- statement:
--   The Crv construction uses the degree eq sum eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DegreeSumEigenSubDegrees.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DegreeSumEigenSubDegrees.lean#L10-L11

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_1b.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChSplit
import Definitions.hex_95.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeSumEigenSubDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv

theorem GlobalTheory.CompanionTheory.Ar.Crv.degree_eq_sum_eigen : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L : C.I → AddSubgroup V) (O k S : Type) [CommRing O] [Field k] [Algebra k K] [Fintype S] [DecidableEq S] (χ : S → (O →+* k)), IsSplit χ → (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → ∀ ρ : O →+* Module.End K V, IsBun C L → (∀ a, IsHom C L L (ρ a)) → deg C L = ∑ s, subDeg C L (eig (fun a => ρ a) (fun a => algebraMap k K (χ s a))) := by sorry
