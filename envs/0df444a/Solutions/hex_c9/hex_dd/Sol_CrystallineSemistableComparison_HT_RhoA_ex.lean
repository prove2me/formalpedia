-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.RhoA.ex
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:43:46.604422+00:00
-- url     : https://prove2.me/submissions/a07ae033-102b-40fb-b2fa-3bf6001f9793

import Mathlib
import Definitions.hex_60.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RhoExA
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_2d.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmulAbs
import Theorems.hex_5b.hex_59.Thm_CrystallineSemistableComparison_AdicGeo_proper_p
import Theorems.hex_9d.hex_62.Thm_CrystallineSemistableComparison_HT_RhoA_exu
import Theorems.hex_40.hex_07.Thm_CrystallineSemistableComparison_HT_RhoA_lift_gr
import Theorems.hex_78.hex_6b.Thm_CrystallineSemistableComparison_HT_RhoA_ok_dv
import Theorems.hex_e6.hex_3c.Thm_CrystallineSemistableComparison_HT_RhoA_rS_tr
import Theorems.hex_b5.hex_c7.Thm_CrystallineSemistableComparison_HT_RhoA_tf_dom
import Theorems.hex_cd.hex_51.Thm_CrystallineSemistableComparison_HT_RhoA_unit_B
import Theorems.hex_5e.hex_fd.Thm_CrystallineSemistableComparison_OK_dvr
import Theorems.hex_26.hex_76.Thm_CrystallineSemistableComparison_Pb_afg_a
import Theorems.hex_ee.hex_48.Thm_CrystallineSemistableComparison_Pb_bcOn_false
import Theorems.hex_cd.hex_d8.Thm_CrystallineSemistableComparison_Pb_cov_ex
import Theorems.hex_0e.hex_ba.Thm_CrystallineSemistableComparison_Pb_fin_o
import Theorems.hex_41.hex_3c.Thm_CrystallineSemistableComparison_Pb_kh1
import Theorems.hex_a2.hex_93.Thm_CrystallineSemistableComparison_Pb_kh2
import Theorems.hex_c9.hex_7f.Thm_CrystallineSemistableComparison_Pb_kh3
import Theorems.hex_ae.hex_44.Thm_CrystallineSemistableComparison_Pb_poly_tf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb
set_option maxHeartbeats 4000000
theorem finO' : True ∧ FinO := ⟨trivial, fin_o kh1 @poly_tf kh2 kh3.2⟩
end CrystallineSemistableComparison.Pb
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb
theorem afgA : AfgA := afg_a bcOn_false finO'.2
end CrystallineSemistableComparison.Pb
end
end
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
theorem solution [FiniteDimensional ℚ_[l] K] (hM : M.Sm) (r j : ℕ) (hr : r < m) (x : Y.Fam M r j) (hx : CB.Comp x) : ∃! w, L.Rho x w := by
  haveI := AdicGeo.proper_p hM.1
  haveI : IsDiscreteValuationRing (OK l K) := OK_dvr
  obtain ⟨U⟩ := (cov_ex M.p).1 hM.2
  obtain ⟨k, h1, h2⟩ := lift_gr afgA L.γ l m ok_dv (tf_dom (Fact.out : l.Prime).ne_zero ok_dv (by omega)) L.lat M.p U r hr j
  obtain ⟨z, hz⟩ := h1 (fun n => (L.rS M r n).pull j (x n)) fun n =>
    (rS_tr L M r j n (x (n + 1))).symm.trans (congrArg ((L.rS M r n).pull j) (hx n))
  exact exu (L.bG M r j) (fun n => redG' (L.QA M) ((l : L.A) ^ n) r j) l (unit_B L) (fun n => (L.rS M r n).pull j (x n))
    (2 * k) z hz k h2
