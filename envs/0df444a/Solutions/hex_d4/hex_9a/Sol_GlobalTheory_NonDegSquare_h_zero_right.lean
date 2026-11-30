-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.h_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:38.053067+00:00
-- url     : https://prove2.me/submissions/7362de57-3fca-46c1-9060-3403ce6f0851

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_9b.hex_a5.Thm_GlobalTheory_NonDegSquare_zc_zero
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_NonDegSquare_sb_zero
import Theorems.hex_0c.hex_80.Thm_P2M_GlobalTheory_NonDegSquare_sb_zero__9b3a7b7ab321
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_RowLawSquare_substPointsPowerSeries_eval_two
import Theorems.hex_0c.hex_4d.Thm_GlobalTheory_RowLawSquare_zc1
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt
import Theorems.hex_86.hex_eb.Thm_P2M_GlobalTheory_RowLawSquare_sb_pt__081ed428b3ec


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
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {σ τ : Type}
namespace GlobalTheory.NonDegSquare
theorem _root_.solution {b : Fin dd → MvPowerSeries τ C} (hb : Zc b) : sb ![b, 0] Y.h = 0 := by
  have h := zc1 hb
  have e := congrArg (sb ![b]) Y.gauge.ax1
  rwa [substPointsPowerSeries_eval_two h (zc_pt _) zc_zero, sb_zero' h, sb_pt' h, sb_zero h] at e
end GlobalTheory.NonDegSquare
