-- Prove2me | solution 1 for PositivityTheory.LocInh.aB_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:28.017361+00:00
-- url     : https://prove2.me/submissions/604ac6de-87f6-4137-99dd-3fcec23a75a3

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Theorems.hex_9d.hex_bc.Thm_PositivityTheory_LocInh_frob_oD_apply
import Theorems.hex_dd.hex_8f.Thm_PositivityTheory_LocInh_frob_aB_apply
import Theorems.hex_e8.hex_0f.Thm_PositivityTheory_LocInh_frob_coeff_tiltMap
import Theorems.hex_36.hex_71.Thm_PositivityTheory_LocInh_frob_tilt_root
import Theorems.hex_c4.hex_f9.Thm_PositivityTheory_LocInh_frob_iota_teich
import Theorems.hex_56.hex_64.Thm_PositivityTheory_LocInh_frob_ainfMap_teich
import Theorems.hex_79.hex_b1.Thm_P2M_PositivityTheory_LocInh__CD_uB_4220527536fc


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
theorem _root_.solution (c : ↥(MaximalUnramifiedExtension l)) (m : ℕ) (hm : 0 < m) (hl : ¬ l ∣ m) (hc : (c : Om l) ^ m = 1)
    (xb : OCb l)
    (hx : ∀ k : ℕ, ∃ y : OC l, (y : ℂ_[l]) ^ (l ^ k) = ((c : Om l) : ℂ_[l]) ∧ y ^ m = 1 ∧
      PreTilt.coeff k xb = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y) :
    Per6.aB l (WittVector.teichmuller l xb) = uB l c := by
  choose y h1 h2 h3 using hx
  have hco : m.Coprime l := ((Fact.out : l.Prime).coprime_iff_not_dvd.2 hl).symm
  obtain ⟨hp, hu⟩ := frob_tilt_root hm hco (Per6.tiltMap l xb) (fun k => Per6.intEquiv l (y k)) h1
    (fun k => by rw [← map_pow, h2, map_one]) (fun k => frob_coeff_tiltMap xb k (y k) (h3 k))
  apply ιCD_injective
  refine ((congrArg (ιCD l) (frob_aB_apply _)).trans (ιCD_cB _)).trans (Eq.trans ?_ (ιCD_uB c).symm)
  rw [cD_apply, frob_oD_apply, frob_ainfMap_teich, frob_iota_teich hm hc _ hp hu]
end PositivityTheory.LocInh
