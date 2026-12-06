-- Prove2me | solution 1 for GlobalTheory.Inhab.exists_pelUnif_torsionIso_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:31:05.020159+00:00
-- url     : https://prove2.me/submissions/bcff20b3-94a4-4369-ab86-e26475ed3757

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_71.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AdmissibleBasePowerSeries
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTriplesTorsionStatement
import Definitions.hex_bc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcWitnessModelPointStatement
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifTorsionIsoNontrivial
import Theorems.hex_0b.hex_dc.Thm_GlobalTheory_T_arc_witness_model_point
import Theorems.hex_ca.hex_02.Thm_GlobalTheory_T_linearUniformisation_triples_torsion
import Theorems.hex_b6.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_admissibleBase_powerSeries
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.Inhab
theorem solution : PartI → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E) (t : SAB H (Sp (PowerSeries ℂ))) (P : PELUnif (Ideal.span {PowerSeries.X}) t), P.TorsionIso ∧ Nontrivial P.D.toPre.X := by
  intro h
  obtain ⟨E, i₁, i₂, i₃, H, D, l, Xo, c, W₀, Y, bF, j₁, j₂, a, χ, w, g, ty, Fu, -, -, -, -, -, -, hn, -⟩ :=
    GlobalTheory.T.arc_witness_model_point h
  haveI : CharZero (PowerSeries ℂ) := algebraRat.charZero _
  obtain ⟨P, hD, -, -, hP⟩ := GlobalTheory.T.linearUniformisation_triples_torsion E H (PowerSeries ℂ) _ (admissibleBase_powerSeries ℂ) w.t w.P.D w.P.A w.P.U w.P.bundle
  exact ⟨E, i₁, i₂, i₃, H, w.t, P, hP, hD ▸ hn⟩
