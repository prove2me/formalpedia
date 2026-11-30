-- Prove2me | Theorems.hex_18.hex_cd.Thm_GlobalTheory_exists_algebraic_point_of_fiber
-- name    : GlobalTheory.exists_algebraic_point_of_fiber
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:18.557537+00:00
-- url     : https://prove2.me/theorems/18cdba1a-6996-5e9b-8df6-0670092b3ce0
-- title:
--   Global Theory: exists algebraic point of fiber
-- statement:
--   The Global Theory construction uses the exists algebraic point of fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGeometricPointAlgebraic.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGeometricPointAlgebraic.lean#L8-L50

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_c7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricPointAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.exists_algebraic_point_of_fiber : ∀ {A : Type} [CommRing A] {B : Scheme.{0}} (f : Sp A ⟶ B)
    [LocallyOfFiniteType f] (x : Sp A) (K' : Type) [Field K']
    [IsAlgClosed K'] (ι : B.residueField (f x) →+* K'),
    ∃ ψ₁ : A →+* K', spMap ψ₁ ≫ f = spMap ι ≫ B.fromSpecResidueField (f x) ∧
      ∀ r, @IsAlgebraic (B.residueField (f x)) K' _ _ ι.toAlgebra (ψ₁ r) := by sorry
