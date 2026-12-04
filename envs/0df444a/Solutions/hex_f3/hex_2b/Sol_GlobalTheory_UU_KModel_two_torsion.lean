-- Prove2me | solution 1 for GlobalTheory.UU.KModel.two_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:33:55.483627+00:00
-- url     : https://prove2.me/submissions/129b0135-642b-4a5f-ac4c-6d4226eb2612

import Mathlib
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Definitions.hex_24.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_InKLbPowIffPowEqOne
import Theorems.hex_3d.hex_14.Thm_GlobalTheory_UU_KModel_inK_lbPow_iff_pow_eq_one
import Theorems.hex_4d.hex_ba.Thm_GlobalTheory_TorusAlg_Test_square_lattice
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KModel
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] {L : LB B.left} {T : Over S}
namespace GlobalTheory.UU.KModel
theorem _root_.solution (H : TorusAlgebraic) (h : KerPowSt) :
    ∃ (P : PolAV (Sp ℂ)) (x : 𝟙_ (Over (Sp ℂ)) ⟶ P.A), P.g = 1 ∧
      ¬ InK P.A P.L x ∧ InK P.A (lbPow P.L 2) x ∧ ¬ InK P.A (lbPow P.L 3) x := by
  obtain ⟨P, -, -, hg, -, -, ⟨x, h₁, h₂⟩, -⟩ := TorusAlg.Test.square_lattice H
  refine ⟨P, x, hg, fun hx => h₁ (hx.eq_one P.ktriv),
    (inK_lbPow_iff_pow_eq_one h P (by norm_num) x).2 ((pow_two x).trans h₂), fun hx => h₁ ?_⟩
  have e := (inK_lbPow_iff_pow_eq_one h P (by norm_num) x).1 hx
  rwa [pow_succ, pow_two, h₂, _root_.one_mul] at e
end GlobalTheory.UU.KModel
