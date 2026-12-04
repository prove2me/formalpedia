-- Prove2me | solution 1 for GlobalTheory.T.exists_complexAbelianVariety_sectionRatio_affine_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:58:58.881509+00:00
-- url     : https://prove2.me/submissions/d09e8b40-b90a-445b-bb59-61112523698b

import Mathlib
import Definitions.hex_40.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexAbelianVarietySectionRatioAffineCov
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_1b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexAbelianVarietySectionRatioAffineCovStatement
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_37.hex_be.Thm_GlobalTheory_RatioCover_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∃ (n : ℕ) (W : Fin n → A.left.Opens) (r : ∀ k, Fin n → Γ(A.left, W k)), IsRatioCover u.ex W r := by
  first | exact @GlobalTheory.RatioCover.main | exact GlobalTheory.RatioCover.main | (intros; apply GlobalTheory.RatioCover.main <;> assumption)
end _root_.GlobalTheory.T
