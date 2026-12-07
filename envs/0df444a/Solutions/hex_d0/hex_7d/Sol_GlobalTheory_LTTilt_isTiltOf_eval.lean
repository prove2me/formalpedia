-- Prove2me | solution 1 for GlobalTheory.LTTilt.isTiltOf_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:17:30.051136+00:00
-- url     : https://prove2.me/submissions/fd9ea4e2-c0d2-4312-bacd-6f10330c92cb

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_88.hex_66.Thm_GlobalTheory_LTTilt_isTiltOf_sub
import Theorems.hex_db.hex_2b.Thm_GlobalTheory_LTTilt_isTiltOf_mul
import Theorems.hex_5b.hex_24.Thm_GlobalTheory_LTTilt_isTiltOf_pow
import Theorems.hex_be.hex_13.Thm_GlobalTheory_LTTilt_isTiltOf_sum
import Theorems.hex_f8.hex_72.Thm_GlobalTheory_LTTilt_untilt_ne_zero
import Theorems.hex_af.hex_9c.Thm_GlobalTheory_LTTilt_dvd_of_isTiltOf
import Theorems.hex_1f.hex_52.Thm_GlobalTheory_LTTilt_norm_tail_le
import Theorems.hex_64.hex_de.Thm_GlobalTheory_LTTilt_natCast_mem_span_intToOC
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_LTTilt_not_isUnit_intToOC
import Theorems.hex_02.hex_32.Thm_GlobalTheory_LTTilt_isTiltOf_red_inO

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB
open GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) {x : OCb l} {v : ℕ → OC l}
    (hx : IsTiltOf (fK K) (intToOC K π) x v) (hx0 : x ≠ 0) (G : PowerSeries ↥(OL K)) {w : ℕ → OC l} {z : OCb l}
    (hw : ∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i G) * v n ^ i : OC l) : ℂ_[l])) (w n : ℂ_[l]))
    (hz : IsTiltOf (fK K) (intToOC K π) z w) (M : ℕ) :
    z - ∑ i ∈ Finset.range M, red K (inO K (PowerSeries.coeff i G)) * x ^ i ∈ span {x ^ M} := by
  have hS : IsTiltOf (fK K) (intToOC K π) (∑ i ∈ Finset.range M, red K (inO K (PowerSeries.coeff i G)) * x ^ i)
      (fun n => ∑ i ∈ Finset.range M, intToOC K (PowerSeries.coeff i G) * v n ^ i) :=
    isTiltOf_sum (v := fun i n => intToOC K (PowerSeries.coeff i G) * v n ^ i) _
      fun i _ => isTiltOf_mul (isTiltOf_red_inO K hπ _) (isTiltOf_pow hx i)
  have hD := isTiltOf_sub hz hS
  have hx0' : (x ^ M).untilt ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero M (untilt_ne_zero hx0)
  rw [Ideal.mem_span_singleton]
  refine dvd_of_isTiltOf (Nat.pos_of_ne_zero (NeZero.ne (fK K))) (not_isUnit_intToOC K hπ)
    (natCast_mem_span_intToOC K hπ) hD (isTiltOf_pow hx M) hx0' fun n => ?_
  have := norm_tail_le (fun i => intToOC K (PowerSeries.coeff i G)) (v n) (w n) (hw n) M
  push_cast at this ⊢
  rw [norm_pow]
  exact this
end GlobalTheory.LTTilt
