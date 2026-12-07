-- Prove2me | Theorems.hex_23.hex_bf.Thm_GlobalTheory_T_norm_group_index_two
-- name    : GlobalTheory.T.norm_group_index_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:29:59.737975+00:00
-- url     : https://prove2.me/theorems/23bf49be-9475-5c68-9fd9-6b698bc182e0
-- title:
--   T: norm group index two
-- statement:
--   The T construction uses the norm group index two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormGroupIndexTwoStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormGroupIndexTwoStatement.lean#L7-L8

import Mathlib
import Definitions.hex_68.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGroupIndexTwo
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGroupIndexTwoStatement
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

theorem GlobalTheory.T.norm_group_index_two : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (η : Fˣ →* ℂˣ), Continuous η → (∀ a : Fˣ, ((η a : ℂˣ) : ℂ) = nsg E (a : F)) → ∀ κ : ℝ, FibProp F E κ → ∀ f : F → ℂ, f ∈ schwartzBruhat F → localZeta (fun x : E => f (Algebra.norm F x)) 1 (1 / 2) = (κ / 2 : ℂ) * (localZeta f 1 (1 / 2) + localZeta f η (1 / 2)) := by sorry
