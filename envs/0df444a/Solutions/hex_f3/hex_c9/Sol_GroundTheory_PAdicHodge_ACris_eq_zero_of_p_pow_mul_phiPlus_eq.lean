-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.eq_zero_of_p_pow_mul_phiPlus_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:20:18.322819+00:00
-- url     : https://prove2.me/submissions/5567ff46-accc-4d1e-bb31-ee48e987ea35

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Theorems.hex_64.hex_cf.Thm_GroundTheory_PAdicHodge_ACris_mem_pow_of_p_pow_mul_phi_eq
import Theorems.hex_0b.hex_96.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_aCris_injective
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {y : BCrisPlus ℂ_[p] p} {m : ℕ} (hm : 1 ≤ m)
    (hy : (p : BCrisPlus ℂ_[p] p) ^ m * phiPlus ℂ_[p] p y = y) : y = 0 := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (p : ACris ℂ_[p] p)) y
  obtain ⟨k, hk⟩ := s.2
  simp only at hs
  rw [← hk, map_pow, map_natCast] at hs
  have h1 := congrArg (phiPlus ℂ_[p] p) hs
  rw [map_mul, map_pow, map_natCast, phiPlus_algebraMap] at h1
  have ha : (p : ACris ℂ_[p] p) ^ m * phi ℂ_[p] p a = a := by
    apply algebraMap_aCris_injective
    rw [map_mul, map_pow, map_natCast, ← h1, ← hs]
    conv_rhs => rw [← hy]
    ring
  have ha0 : a = 0 := IsHausdorff.haus' (I := 𝔭) a fun j => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact mem_pow_of_p_pow_mul_phi_eq hm ha j
  rw [ha0, map_zero] at hs
  exact (isUnit_p_bCrisPlus.pow k).mul_left_eq_zero.1 hs
end GroundTheory.PAdicHodge.ACris
