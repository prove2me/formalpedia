-- Prove2me | Theorems.hex_03.hex_bd.Thm_GlobalTheory_T_prime_of_ringOn_eq_nonunits_at_point
-- name    : GlobalTheory.T.prime_of_ringOn_eq_nonunits_at_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:04:02.180341+00:00
-- url     : https://prove2.me/theorems/03bd71dd-5189-563e-9b4d-f5ae62de182c
-- title:
--   T: prime of ring On eq nonunits at point
-- statement:
--   The T construction uses the prime of ring On eq nonunits at point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeOfRingOnEqNonunitsAtPointStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeOfRingOnEqNonunitsAtPointStatement.lean#L13-L14

import Mathlib
import Definitions.hex_c1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOfRingOnEqNonunitsAtPoint
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOfRingOnEqNonunitsAtPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Points RatModel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prime_of_ringOn_eq_nonunits_at_point : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (U : M.Z.Opens), IsAffineOpen U → (U : Set M.Z).Nonempty → ∀ P : Ideal (M.ringOn (U : Set M.Z)), P.IsPrime → ∃ z ∈ U, ∀ a : M.ringOn (U : Set M.Z), a ∈ P ↔ ((a : Ω) = 0 ∨ (a : Ω)⁻¹ ∉ M.O z) := by sorry
