-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.H2.Hyp.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:03.225608+00:00
-- url     : https://prove2.me/submissions/f1930ef4-c6cc-442f-98fc-24cad8f351e3

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
import Theorems.hex_74.hex_0a.Thm_CrystallineSemistableComparison_HT_H2_isCo
import Theorems.hex_63.hex_b4.Thm_CrystallineSemistableComparison_HT_H2_Hyp_gam_eq
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul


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
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K}
variable (S : ∀ m, Lv Y (m + 1))
variable {S}
open CrystallineSemistableComparison.HT.H2.Hyp
variable (H : Hyp S) {M : Model l K} (hM : M.Sm)
include H hM
namespace CrystallineSemistableComparison.HT.H2.Hyp
theorem _root_.solution (h1 : CB.Comp (Y.oneS M)) (φ : Module.Dual K (Hdg M.q 0 0)) : gam S (Y.oneS M) 0 φ = kC K (φ (oneH M.q)) := by
  rw [H.gam_eq hM le_rfl h1 (H.mul.one (S 0) M), ← (S 0).θ_K]
  exact (isCo H.co (S 0) hM 0 Nat.one_pos).same 0 le_rfl _ _
end CrystallineSemistableComparison.HT.H2.Hyp
