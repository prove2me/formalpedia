-- Prove2me | solution 1 for GlobalTheory.Mean4O.ProjEx.tieAr_thick
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:09.543842+00:00
-- url     : https://prove2.me/submissions/06b6643a-9cd3-4d41-9fe1-84e9fdc7379e

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_95.hex_ed.Thm_GlobalTheory_Mean4O_ProjEx_tieArOn_univ
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_Mean4O_TieArOn_thick
import Theorems.hex_d7.hex_67.Thm_GlobalTheory_Mean4O_TieArOn_tieAr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {D : D7} {Y : ShimX D.what₂.Tau}
open GlobalTheory.Mean4O.ProjEx
theorem solution (hE : GlobalTheory.Published.ArExists) (D : D7) : TieAr (thickeningHeights (aux D) ℕ) := by
  exact ((tieArOn_univ hE D).thick ℕ).tieAr
