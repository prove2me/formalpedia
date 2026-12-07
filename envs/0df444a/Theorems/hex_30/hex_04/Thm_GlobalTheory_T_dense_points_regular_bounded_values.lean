-- Prove2me | Theorems.hex_30.hex_04.Thm_GlobalTheory_T_dense_points_regular_bounded_values
-- name    : GlobalTheory.T.dense_points_regular_bounded_values
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:45:54.020581+00:00
-- url     : https://prove2.me/theorems/3004ac7d-1294-531b-bc87-0ce399ff054e
-- title:
--   T: dense points regular bounded values
-- statement:
--   The T construction uses the dense points regular bounded values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensePointsRegularBoundedValuesStatement.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensePointsRegularBoundedValuesStatement.lean#L10-L17

import Mathlib
import Definitions.hex_9a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensePointsRegularBoundedValues
import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ac.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensePointsRegularBoundedValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dense_points_regular_bounded_values : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (N : ℕ) (f : Fin N → Y.Fn),
  (∃ U : Y.X.Opens, (U : Set Y.X).Nonempty ∧ ∀ x ∈ U, ∀ i, RegAt x (f i)) →
  ∃ S : Set Y.X, (∀ x ∈ S, IsClosed ({x} : Set Y.X)) ∧ Dense S ∧ (∀ x ∈ S, ∀ i, RegAt x (f i)) ∧
    ∃ (a : ℝ) (b : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support b).Finite ∧ ∀ x ∈ S,
      (∀ (σ : F →+* ℂ) (z : Pts Y σ), under z = x → ∀ i, ‖ratVal (f i) z‖ ≤ a) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), below y.1 = x → ∀ i,
        e.w (valAt y.1 (f i)) ≤ Real.exp (b v)) := by sorry
