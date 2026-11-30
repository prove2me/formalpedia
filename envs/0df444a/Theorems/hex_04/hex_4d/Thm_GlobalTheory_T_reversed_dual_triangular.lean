-- Prove2me | Theorems.hex_04.hex_4d.Thm_GlobalTheory_T_reversed_dual_triangular
-- name    : GlobalTheory.T.reversed_dual_triangular
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:18:29.187135+00:00
-- url     : https://prove2.me/theorems/044df1da-35e0-53a1-a9e1-3430ca1dc081
-- title:
--   T: reversed dual triangular
-- statement:
--   The T construction uses the reversed dual triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReversedDualTriangularStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReversedDualTriangularStatement.lean#L10-L14

import Mathlib
import Definitions.hex_08.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReversedDualTriangular
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_9e.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReversedDualTriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reversed_dual_triangular : ∀ (Ω : Type) [Field Ω] (r : ℕ) (w w' v v' : Module.Basis (Fin r) Ω (Fin r → Ω)),
    (∀ i j, w i ⬝ᵥ v j = if i = j.rev then 1 else 0) → (∀ i j, w' i ⬝ᵥ v' j = if i = j.rev then 1 else 0) →
    (∀ i j, i < j → w.repr (w' i) j = 0) →
    (∀ i j, i < j → v.repr (v' i) j = 0) ∧ ∀ i, v.repr (v' i) i * w.repr (w' i.rev) i.rev = 1 := by sorry
