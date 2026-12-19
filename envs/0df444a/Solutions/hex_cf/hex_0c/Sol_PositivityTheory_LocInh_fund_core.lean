-- Prove2me | solution 1 for PositivityTheory.LocInh.fund_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:37:01.675439+00:00
-- url     : https://prove2.me/submissions/ddaa8a6b-a4b5-4a7a-bee3-a034362d481d

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
import Theorems.hex_bc.hex_43.Thm_PositivityTheory_LocInh_fund_map_eigen
import Theorems.hex_a9.hex_6f.Thm_PositivityTheory_LocInh_fund_mem_span
import Theorems.hex_17.hex_f8.Thm_PositivityTheory_LocInh_fund_cancel
import Theorems.hex_46.hex_9c.Thm_PositivityTheory_LocInh_fund_iota_tA
import Theorems.hex_3a.hex_09.Thm_PositivityTheory_LocInh_fund_iota_tA_ne_zero
import Theorems.hex_ec.hex_b0.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_algebraMap_mul_pow_of_phiPlus_eq
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution {y : ACris.ACris ℂ_[l] l} {m n : ℕ} {z : Per6.BdRp l}
    (hy : ACris.phi ℂ_[l] l y = (l : ACris.ACris ℂ_[l] l) ^ n * y)
    (hz : ACris.iota ℂ_[l] l y = ACris.iota ℂ_[l] l (l : ACris.ACris ℂ_[l] l) ^ m *
      ACris.iota ℂ_[l] l (Per6.tA l) ^ n * z) :
    ∃ q : ℚ_[l], z = algebraMap ℚ_[l] (Per6.BdRp l) q := by
  obtain ⟨q, hq⟩ := ACris.exists_eq_algebraMap_mul_pow_of_phiPlus_eq (untilt_epsilon (p := l))
    untilt_frobeniusEquiv_symm_epsilon_ne_one n
    (fund_map_eigen ACris.phiPlus_algebraMap hy)
    (fund_mem_span fund_iota_tA ((ACris.iotaPlus_algebraMap y).trans hz))
  exact ⟨_, fund_cancel ACris.iotaPlus_algebraMap ACris.iotaPlus_algebraMap_padic
    (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) fund_iota_tA_ne_zero hz hq⟩
end PositivityTheory.LocInh
