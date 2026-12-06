-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_phiPlus_eq_pow_theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:23:37.173513+00:00
-- url     : https://prove2.me/submissions/4f38109a-4c11-4c5f-a3af-15b51ffa2fd2

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Theorems.hex_5a.hex_c6.Thm_GroundTheory_PAdicHodge_ACris_exists_phi_eq_p_mul_theta_eq
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_da.hex_c8.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_eq_of_mul_eq
import Theorems.hex_1b.hex_58.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iota
import Theorems.hex_f5.hex_08.Thm_GroundTheory_PAdicHodge_norm_natCast_p_lt_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
section Padic
end Padic
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.PAdicHodge
open _root_.WittVector
namespace ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := K) p
theorem thetaField_iotaPlus_algebraMap (x : ACris K p) :
    θdR (iotaPlus K p (algebraMap (ACris K p) (BCrisPlus K p) x)) = (theta K p x : K) := by
  rw [iotaPlus_algebraMap, thetaField_iota]
end ACris
end GroundTheory.PAdicHodge
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
section Plus
set_option maxHeartbeats 1600000
theorem exists_phiPlus_eq_theta_eq (c : ℂ_[p]) :
    ∃ y : (BCrisPlus ℂ_[p] p), phiPlus ℂ_[p] p y = (p : (BCrisPlus ℂ_[p] p)) * y ∧ θdR (iotaPlus ℂ_[p] p y) = c := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖(p : ℂ_[p]) ^ N * c‖ ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, by simp⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hc))
      (norm_natCast_p_lt_one (p := p))
    refine ⟨N, ?_⟩
    rw [norm_mul, norm_pow]
    calc ‖(p : ℂ_[p])‖ ^ N * ‖c‖ ≤ ‖c‖⁻¹ * ‖c‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)
  set c' : 𝒪 := ⟨(p : ℂ_[p]) ^ N * c, mem_normInteger.2 hN⟩ with hc'
  have hc'' : (c' : ℂ_[p]) = (p : ℂ_[p]) ^ N * c := rfl
  obtain ⟨u, hφ, hθ⟩ := exists_phi_eq_p_mul_theta_eq c'
  obtain ⟨y, hy⟩ : ∃ y : (BCrisPlus ℂ_[p] p), y * (p : (BCrisPlus ℂ_[p] p)) ^ (N + 2) = algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) u :=
    ⟨algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) u * Ring.inverse (p : (BCrisPlus ℂ_[p] p)) ^ (N + 2), by
      rw [mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ isUnit_p_bCrisPlus, one_pow, mul_one]⟩
  refine ⟨y, by simpa using phiPlus_eq_of_mul_eq hy (m := 1) (by rw [hφ, pow_one]), ?_⟩
  have h := congrArg (fun z => θdR (iotaPlus ℂ_[p] p z)) hy
  simp only [map_mul, map_pow, map_natCast, thetaField_iotaPlus_algebraMap, hθ] at h
  have hp0 : (p : ℂ_[p]) ^ (N + 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  apply mul_right_cancel₀ hp0
  rw [h]
  push_cast
  rw [hc'']
  ring
end Plus
end ACris
end GroundTheory.PAdicHodge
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
set_option maxHeartbeats 1600000
theorem solution {m : ℕ} (hm : 1 ≤ m) (c : ℂ_[p]) :
    ∃ y : (BCrisPlus ℂ_[p] p), phiPlus ℂ_[p] p y = (p : (BCrisPlus ℂ_[p] p)) ^ m * y ∧ θdR (iotaPlus ℂ_[p] p y) = c := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨y1, h1, h1'⟩ := exists_phiPlus_eq_theta_eq c
  obtain ⟨y0, h0, h0'⟩ := exists_phiPlus_eq_theta_eq (p := p) 1
  refine ⟨y1 * y0 ^ k, ?_, ?_⟩
  · rw [map_mul, map_pow, h1, h0]
    ring
  · rw [map_mul, map_mul, map_pow, map_pow, h1', h0', one_pow, mul_one]
