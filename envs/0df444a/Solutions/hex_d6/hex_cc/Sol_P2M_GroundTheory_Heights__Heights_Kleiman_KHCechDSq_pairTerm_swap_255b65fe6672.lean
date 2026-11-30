-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_swap_255b65fe6672
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:49.937138+00:00
-- url     : https://prove2.me/submissions/3b1b4fcd-dc06-46cb-a4ed-ab47f8406ae5

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_27.hex_37.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_comm_f699967a5e4a
import Theorems.hex_30.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_sg_swap_e8fe952c3e9b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution (n : ℕ) (φ : KH.CechC S ι M n) (I : ∀ k, Finset (ι k)) {p q : Σ k, ι k}
    (hp : p ∈ Finset.univ.sigma I) (hq : q ∈ Finset.univ.sigma I) (hpq : p ≠ q) :
    pairTerm S M n φ I p q + pairTerm S M n φ I q p = 0 := by
  unfold pairTerm
  rw [rem_comm I q p]
  by_cases h : (∀ l, (rem (rem I p) q l).Nonempty) ∧ ∑ l, ((rem (rem I p) q l).card - 1) = n
  · rw [if_pos h, if_pos h, sg_swap I hp hq hpq h.1, neg_zsmul, neg_add_cancel]
  · rw [if_neg h, if_neg h, add_zero]
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
