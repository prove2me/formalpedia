-- Prove2me | solution 1 for GlobalTheory.MemLoc.PhiFix.exists_pow_pred_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:17.843329+00:00
-- url     : https://prove2.me/submissions/9de27c09-9e34-43d2-84da-93821c03e94e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiFix
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.PhiFix
theorem _root_.solution (n : ℕ) :
    ∃ c : ℤ_[l], (((n + 1).factorial : ℕ) : ℤ_[l]) * c = (l : ℤ_[l]) ^ n := by
  have h0 : (((n + 1).factorial : ℕ) : ℤ_[l]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have hv : ((((n + 1).factorial : ℕ) : ℤ_[l])).valuation ≤ n := by
    have h := PadicInt.valuation_coe (((n + 1).factorial : ℕ) : ℤ_[l])
    rw [PadicInt.coe_natCast, Padic.valuation_natCast] at h
    have h' : padicValNat l (n + 1).factorial = ((((n + 1).factorial : ℕ) : ℤ_[l])).valuation := by
      exact_mod_cast h
    rw [← h']
    exact Nat.lt_succ_iff.1 (padicValNat_factorial_lt_of_ne_zero l n.succ_ne_zero)
  have hs := PadicInt.unitCoeff_spec h0
  have : (((n + 1).factorial : ℕ) : ℤ_[l]) ∣ (l : ℤ_[l]) ^ n := by
    rw [hs, Units.mul_left_dvd]
    exact pow_dvd_pow _ hv
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩
end GlobalTheory.MemLoc.PhiFix
