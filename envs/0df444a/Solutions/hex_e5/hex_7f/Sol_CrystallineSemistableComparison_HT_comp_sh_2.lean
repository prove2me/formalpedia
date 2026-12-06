-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.comp_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:47:16.579484+00:00
-- url     : https://prove2.me/submissions/53bf6b03-cf8f-4a59-8f08-725a8a3cc6ba

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Theorems.hex_52.hex_7f.Thm_CrystallineSemistableComparison_HT_pd_om_sh
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {M N : Model l K} {r r' j : ℕ}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (ht : TFil l) (k : ℕ) (h : r + k = r') {x : Fam M r j} (hx : Comp x) : Comp (shS ht k h x) := fun n =>
  (pd_om_sh (CrystallineSemistableComparison.SH.redM (B.schFn M.p) (okToOC l K) false n) (B.red_cris _ n.le_succ) (ht (base l) (n + 1)) (ht (base l) n)
    k h j (x (n + 1))).trans (congrArg ((pdSh (M.L false n) ((base l).cris n) (ht (base l) n) k h).pull j) (hx n))
end CrystallineSemistableComparison.HT
