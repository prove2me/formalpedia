-- Prove2me | solution 1 for GlobalTheory.FrameGam.exists_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:11:47.427474+00:00
-- url     : https://prove2.me/submissions/5a741c88-43e0-44d9-b03a-d8de225f9247

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_4c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpFourClauses
import Definitions.hex_5c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PeriodTorusIsTorusAtFrame
import Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodCoordinatesQuadraticRelationStatement
import Definitions.hex_20.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateStatement
import Definitions.hex_53.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateConjStatement
import Definitions.hex_4b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixOfLatticeEndomorphismStatement
import Definitions.hex_4d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneOfTraceFormPreservedStatement
import Definitions.hex_a1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriangularFrameEigenScalarStatement
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupAction
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_T_exists_affine_period_coordinate_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameGam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FrameGam
theorem _root_.solution (X : Data E r) (τ₁ : E →+* ℂ) (h : τ₁ ∉ X.Ψ) (i : ℕ) (hi : X.p0 = i + 1) :
    ∃ κ : Frame X.Ψ r → Fin r → ℂ, ContinuousOn κ X.dom ∧
      (∀ O : Set (Frame X.Ψ r), IsOpen O → O ⊆ X.dom → ∀ x ∈ O, ∀ ξ : Fin r → ℂ,
        ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, ∃ x' ∈ O, κ x' = κ x + t • ξ) ∧
      ∀ x ∈ X.dom, ∀ v, Formalism.L2.PjFree.perFr X x v τ₁ i = κ x ⬝ᵥ Data.emb τ₁ v :=
  GlobalTheory.T.exists_affine_period_coordinate_conj E r X τ₁ h i hi
end GlobalTheory.FrameGam
