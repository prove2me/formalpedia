-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.AdmTest.exists_placeW_nonunit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:39:48.870433+00:00
-- url     : https://prove2.me/submissions/097a75c5-42cc-4f95-93bb-2327f4426224

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationLtOneOfInvNotMem
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
import Theorems.hex_8e.hex_b7.Thm_GlobalTheory_ShFam_Pad_AdmTest_placeW_nonunit
import Theorems.hex_1f.hex_c6.Thm_GlobalTheory_WittFracPlace_exists_jcPin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.AdmTest
variable {D : D7} {p : ℕ} [Fact p.Prime] {la : PlL D p} {jc : DV.KW p →+* ℂ}
namespace GlobalTheory.ShFam.Pad.AdmTest
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] (la : PlL D p) :
    ∃ jc : DV.KW p →+* ℂ, JcPin D p la jc ∧ (p : ℂ) ∈ (placeW D p la jc).nonunits := by
  obtain ⟨jc, h⟩ := GlobalTheory.WittFracPlace.exists_jcPin D p la
  exact ⟨jc, h, placeW_nonunit h⟩
end GlobalTheory.ShFam.Pad.AdmTest
