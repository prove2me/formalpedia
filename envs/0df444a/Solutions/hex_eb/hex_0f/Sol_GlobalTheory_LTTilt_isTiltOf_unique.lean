-- Prove2me | solution 1 for GlobalTheory.LTTilt.isTiltOf_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:56.967489+00:00
-- url     : https://prove2.me/submissions/50461aa6-94f6-417f-abcc-6c26b984ff12

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_LTTilt_coeff_eq_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
variable {O : Type} [CommRing O] {l : ℕ} [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))]
variable (f : ℕ) (π : O)
variable {f π}
namespace GlobalTheory.LTTilt
theorem _root_.solution (hf : 0 < f) (hπl : (l : O) ∈ span {π}) (N : ℕ) (hN : π ^ N ∈ span {(l : O)})
    {v : ℕ → O} {x x' : PreTilt O l} (hx : IsTiltOf f π x v) (hx' : IsTiltOf f π x' v) : x = x' := by
  refine Perfection.ext fun k => ?_
  change PreTilt.coeff k x = PreTilt.coeff k x'
  have hn : k + N ≤ f * (k + N) := Nat.le_mul_of_pos_left _ hf
  obtain ⟨y, hy, hyv⟩ := hx (k + N)
  obtain ⟨y', hy', hyv'⟩ := hx' (k + N)
  have hm : k + (f * (k + N) - k) = f * (k + N) := by omega
  rw [coeff_eq_pow x k (f * (k + N) - k), coeff_eq_pow x' k (f * (k + N) - k), hm, hy, hy', ← map_pow,
    ← map_pow, Ideal.Quotient.eq]
  refine span_pow_le N hN (j := f * (k + N) - k + 1) (by omega) ?_
  refine pow_l_pow_sub_mem _ hπl ?_ _
  have := (span {π}).sub_mem hyv hyv'
  rwa [sub_sub_sub_cancel_right] at this
end GlobalTheory.LTTilt
