-- Prove2me | Theorems.hex_0a.hex_25.Thm_GlobalTheory_EigSum_finrank_eigenspaces_of_separable_minpoly
-- name    : GlobalTheory.EigSum.finrank_eigenspaces_of_separable_minpoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:30:04.783458+00:00
-- url     : https://prove2.me/theorems/0a25a618-f004-501d-9658-adf0fdfe4148
-- title:
--   Eig Sum: finrank eigenspaces of separable minpoly
-- statement:
--   The Eig Sum construction uses the finrank eigenspaces of separable minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenspacesOfSeparableMinpoly.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenspacesOfSeparableMinpoly.lean#L11-L44

import Mathlib
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_f7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenspacesOfSeparableMinpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial NumberField IsDedekindDomain AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.HT
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigSum

theorem GlobalTheory.EigSum.finrank_eigenspaces_of_separable_minpoly
    (Ω V : Type) [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω] [AddCommGroup V] [Module Ω V]
    [FiniteDimensional Ω V] (T : Module.End Ω V) (f : Polynomial Ω) (hm : f.Monic)
    (hs : f.Separable) (h0 : Polynomial.aeval T f = 0)
    (hmin : ∀ g : Polynomial Ω, Polynomial.aeval T g = 0 → f ∣ g) :
    ∑ z ∈ f.roots.toFinset, Module.finrank Ω (T.eigenspace z) = Module.finrank Ω V ∧
      ∀ z ∈ f.roots, T.eigenspace z ≠ ⊥ := by sorry
