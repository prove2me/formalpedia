-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrAgree.isLocalRing_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:00:42.148398+00:00
-- url     : https://prove2.me/submissions/72f149b7-3d3e-4a78-bd97-24c4ea6a7d9b

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
import Theorems.hex_dc.hex_4c.Thm_GlobalTheory_ArcQ_FrAgree_isLocalRing_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
namespace GlobalTheory.ArcQ.FrAgree
theorem _root_.solution (k : Type) [Field k] (n : ℕ) :
    IsLocalRing (DualNumber (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k)} ^ (n + 1))) := by
  have : Nontrivial (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k)} ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.2 fun e => by
      rw [Ideal.pow_eq_top_iff, Ideal.span_singleton_eq_top] at e
      exact e.elim PowerSeries.X_prime.not_unit (Nat.succ_ne_zero n)
  have : IsLocalRing (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k)} ^ (n + 1)) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  exact isLocalRing_dual _
end GlobalTheory.ArcQ.FrAgree
