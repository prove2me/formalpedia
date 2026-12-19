-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.RhoA.ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:59:08.867649+00:00
-- url     : https://prove2.me/submissions/476e1997-8e11-4566-9910-ac67d7b4d357

import Mathlib
import Definitions.hex_60.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RhoExA
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_2d.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmulAbs
import Theorems.hex_78.hex_6b.Thm_CrystallineSemistableComparison_HT_RhoA_ok_dv
import Theorems.hex_b5.hex_c7.Thm_CrystallineSemistableComparison_HT_RhoA_tf_dom
import Theorems.hex_9d.hex_62.Thm_CrystallineSemistableComparison_HT_RhoA_exu
import Theorems.hex_cd.hex_51.Thm_CrystallineSemistableComparison_HT_RhoA_unit_B
import Theorems.hex_e6.hex_3c.Thm_CrystallineSemistableComparison_HT_RhoA_rS_tr
import Theorems.hex_5b.hex_59.Thm_CrystallineSemistableComparison_AdicGeo_proper_p
import Theorems.hex_40.hex_07.Thm_CrystallineSemistableComparison_HT_RhoA_lift_gr
import Theorems.hex_5e.hex_fd.Thm_CrystallineSemistableComparison_OK_dvr
import Theorems.hex_56.hex_a1.Thm_CrystallineSemistableComparison_Pb_afgA
import Theorems.hex_cd.hex_d8.Thm_CrystallineSemistableComparison_Pb_cov_ex
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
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
open Pb
open CrystallineSemistableComparison.HT.RhoA
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
namespace CrystallineSemistableComparison.HT.RhoA
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (hM : M.Sm) (r j : ℕ) (hr : r < m) (x : Y.Fam M r j) (hx : CB.Comp x) : ∃! w, L.Rho x w := by
  haveI := AdicGeo.proper_p hM.1
  haveI : IsDiscreteValuationRing (OK l K) := OK_dvr
  obtain ⟨U⟩ := (cov_ex M.p).1 hM.2
  obtain ⟨k, h1, h2⟩ := lift_gr afgA L.γ l m ok_dv (tf_dom (Fact.out : l.Prime).ne_zero ok_dv (by omega)) L.lat M.p U r hr j
  obtain ⟨z, hz⟩ := h1 (fun n => (L.rS M r n).pull j (x n)) fun n =>
    (rS_tr L M r j n (x (n + 1))).symm.trans (congrArg ((L.rS M r n).pull j) (hx n))
  exact exu (L.bG M r j) (fun n => redG' (L.QA M) ((l : L.A) ^ n) r j) l (unit_B L) (fun n => (L.rS M r n).pull j (x n))
    (2 * k) z hz k h2
end CrystallineSemistableComparison.HT.RhoA
