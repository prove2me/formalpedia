-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Mul.rho_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:03.830807+00:00
-- url     : https://prove2.me/submissions/03179c10-d32f-4321-937a-c57c327c1743

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Definitions.hex_c4.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_PowZeroSmul
import Theorems.hex_bd.hex_cc.Thm_CrystallineSemistableComparison_HT_Mul_b_cup
import Theorems.hex_a4.hex_2d.Thm_CrystallineSemistableComparison_HT_Mul_lifts_cup
import Theorems.hex_94.hex_af.Thm_CrystallineSemistableComparison_HT_Mul_cupG_smul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Mul
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
open CrystallineSemistableComparison.HT.Mul
namespace CrystallineSemistableComparison.HT.Mul
theorem _root_.solution {r r' s i j : ℕ} (h : r + r' = s) (x : Y.Fam M r i) (y : Y.Fam M r' j) (w : HG (L.QB M) r i) (w' : HG (L.QB M) r' j)
    (hr : L.Rho x w) (hr' : L.Rho y w') : L.Rho (CB.cupS h x y) (cupG (L.QB M) h w w') :=
  hr.elim fun e he => he.elim fun z hz => hr'.elim fun e' he' => he'.elim fun z' hz' =>
    ⟨e + e', cupG (L.QA M) h z z', lifts_cup L M h x y e e' z z' hz.1 hz'.1,
      (cupG_smul (L.QB M) h (l : L.B) e e' w w').trans ((congrArg₂ (cupG (L.QB M) h) hz.2 hz'.2).trans (b_cup L M h z z').symm)⟩
end CrystallineSemistableComparison.HT.Mul
