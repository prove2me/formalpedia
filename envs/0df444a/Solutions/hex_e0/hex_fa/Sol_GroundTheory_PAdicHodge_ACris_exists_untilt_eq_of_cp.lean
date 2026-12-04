-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_untilt_eq_of_cp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:59:45.400095+00:00
-- url     : https://prove2.me/submissions/01ad257b-bb20-4f06-ae96-e34460c16a46

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Theorems.hex_89.hex_cb.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_ofCompatible
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (π : 𝒪) : ∃ x : 𝒪♭, PreTilt.untilt x = π := by
  have hp0 : 0 < p := hp.out.pos
  let root : 𝒪 → 𝒪 := fun z =>
    ⟨Classical.choose (IsAlgClosed.exists_pow_nat_eq (z : ℂ_[p]) hp0), mem_normInteger.2 (by
      have h := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (z : ℂ_[p]) hp0)
      have h2 : ‖Classical.choose (IsAlgClosed.exists_pow_nat_eq (z : ℂ_[p]) hp0)‖ ^ p ≤ 1 := by
        rw [← norm_pow, h]; exact mem_normInteger.1 z.2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp0.ne').1 h2)⟩
  have hroot : ∀ z, root z ^ p = z := fun z => Subtype.ext (by
    simp only [root, SubmonoidClass.coe_pow]
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (z : ℂ_[p]) hp0))
  let y : ℕ → 𝒪 := fun n => root^[n] π
  have hy : ∀ n, y (n + 1) ^ p = y n := fun n => by
    simp only [y, Function.iterate_succ_apply', hroot]
  exact ⟨IsPerfectoidField.ofCompatible p y hy, by rw [IsPerfectoidField.untilt_ofCompatible]; rfl⟩
end GroundTheory.PAdicHodge.ACris
