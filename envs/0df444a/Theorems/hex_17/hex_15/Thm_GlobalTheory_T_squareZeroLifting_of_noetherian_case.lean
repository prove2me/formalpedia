-- Prove2me | Theorems.hex_17.hex_15.Thm_GlobalTheory_T_squareZeroLifting_of_noetherian_case
-- name    : GlobalTheory.T.squareZeroLifting_of_noetherian_case
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:43:51.559544+00:00
-- url     : https://prove2.me/theorems/17159437-9376-5ec4-94c5-575dbb4ed6c1
-- title:
--   T: square Zero Lifting of noetherian case
-- statement:
--   The T construction uses the square Zero Lifting of noetherian case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroLiftingOfNoetherianCaseStatement.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroLiftingOfNoetherianCaseStatement.lean#L12-L14

import Mathlib
import Definitions.hex_bf.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCase
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_1f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftingOfNoetherianCaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.squareZeroLifting_of_noetherian_case : AbelianDeRham → (∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (hI : I ^ 2 = 0) (R₀ : Type) [CommRing R₀] (π : R →+* R₀),
    Function.Surjective π → RingHom.ker π = I → LiftObj (divided₂ hI) π ∧ LiftHom (divided₂ hI) π) → SqLifting := by sorry
