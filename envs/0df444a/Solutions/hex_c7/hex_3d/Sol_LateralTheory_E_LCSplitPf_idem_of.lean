-- Prove2me | solution 1 for LateralTheory.E.LCSplitPf.idem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:54:27.357828+00:00
-- url     : https://prove2.me/submissions/7fb22e6a-7342-4b6a-a721-e54ba4863d14

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LCSplitPf
open LateralTheory.E.t_E1Cut
namespace LateralTheory.E.LCSplitPf
theorem _root_.solution : Idem := by
  intro q _ R _ φ
  classical
  let E := fun c : ZMod q => PrimeSpectrum.isIdempotentElemEquivClopens (R := R) |>.symm
    ⟨{x | φ x = c}, φ.isLocallyConstant.isClopen_fiber c⟩
  have hB : ∀ c, PrimeSpectrum.basicOpen (E c).1 = ⟨{x | φ x = c}, (φ.isLocallyConstant.isClopen_fiber c).isOpen⟩ :=
    fun c => PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm _
  have hmem : ∀ (p : PrimeSpectrum R) c, φ p = c ↔ (E c).1 ∉ p.asIdeal := by
    intro p c
    have := congrArg (fun U : TopologicalSpace.Opens (PrimeSpectrum R) => p ∈ U) (hB c)
    simp only [PrimeSpectrum.mem_basicOpen] at this
    exact (this.to_iff.trans (by rfl)).symm
  refine ⟨fun c => (E c).1, ?_, hmem⟩
  have hid : ∀ c, IsIdempotentElem (E c).1 := fun c => (E c).2
  have horth : OrthogonalIdempotents (fun c => (E c).1) := by
    refine ⟨hid, ?_⟩
    intro c d hcd
    apply IsIdempotentElem.eq_zero_of_isNilpotent ((hid c).mul (hid d))
    rw [nilpotent_iff_mem_prime]
    intro J hJ
    by_contra h
    have hc : (E c).1 ∉ J := fun hc => h (J.mul_mem_right _ hc)
    have hd : (E d).1 ∉ J := fun hd => h (J.mul_mem_left _ hd)
    exact hcd (((hmem ⟨J, hJ⟩ c).2 hc).symm.trans ((hmem ⟨J, hJ⟩ d).2 hd))
  refine CompleteOrthogonalIdempotents.of_prod_one_sub horth ?_
  have hP : IsIdempotentElem (∏ c, (1 - (E c).1)) := by
    classical
    induction (Finset.univ : Finset (ZMod q)) using Finset.induction_on with
    | empty => simpa using IsIdempotentElem.one
    | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hid a).one_sub.mul ih
  apply IsIdempotentElem.eq_zero_of_isNilpotent hP
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  rw [Ideal.IsPrime.prod_mem_iff]
  refine ⟨φ ⟨J, hJ⟩, Finset.mem_univ _, ?_⟩
  have hn : (E (φ ⟨J, hJ⟩)).1 ∉ J := (hmem ⟨J, hJ⟩ _).1 rfl
  have h0 : (E (φ ⟨J, hJ⟩)).1 * (1 - (E (φ ⟨J, hJ⟩)).1) ∈ J := by
    rw [mul_sub, mul_one, (hid _).eq, sub_self]; exact J.zero_mem
  exact (hJ.mem_or_mem h0).resolve_left hn
end LateralTheory.E.LCSplitPf
