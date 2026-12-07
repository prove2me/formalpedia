-- Prove2me | Theorems.hex_13.hex_71.Thm_GlobalTheory_T_schwartz_norm_form_pullback
-- name    : GlobalTheory.T.schwartz_norm_form_pullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:31:46.425088+00:00
-- url     : https://prove2.me/theorems/1371b3df-e5a7-5816-a748-18cdd8b6614d
-- title:
--   T: schwartz norm form pullback
-- statement:
--   The T construction uses the schwartz norm form pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzNormFormPullbackStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzNormFormPullbackStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b8.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_b6.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_norm_form_pullback : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (f : F → ℂ), f ∈ schwartzBruhat F → (fun x : E => f (Algebra.norm F x)) ∈ schwartzBruhat E := by sorry
