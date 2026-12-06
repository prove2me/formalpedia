-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_eq_algebraMap_of_phiPlus_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:49:53.108573+00:00
-- url     : https://prove2.me/submissions/12d72019-febd-4ae1-aee9-f9071c84efb0

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Theorems.hex_0b.hex_96.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_aCris_injective
import Theorems.hex_f3.hex_c9.Thm_GroundTheory_PAdicHodge_ACris_eq_zero_of_p_pow_mul_phiPlus_eq
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_40.hex_81.Thm_GroundTheory_PAdicHodge_ACris_iota_padicInt
import Theorems.hex_8d.hex_f1.Thm_GroundTheory_PAdicHodge_ACris_mu_mem_span_periodT
import Theorems.hex_f3.hex_93.Thm_GroundTheory_PAdicHodge_ACris_p_mul_phi_mem_span_mu
import Theorems.hex_05.hex_0a.Thm_GroundTheory_PAdicHodge_ACris_periodTPlus_mul_left_cancel
import Theorems.hex_e8.hex_fe.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_periodTPlus
import Theorems.hex_7a.hex_48.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap
import Theorems.hex_1b.hex_58.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iota
import Theorems.hex_c6.hex_39.Thm_GroundTheory_PAdicHodge_ACris_theta_mem_range_of_phi_eq
import Theorems.hex_28.hex_93.Thm_GroundTheory_PAdicHodge_AInf_isAdicComplete_p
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
noncomputable section
set_option maxHeartbeats 4000000
namespace GroundTheory.PAdicHodge
namespace ACris
section Defs
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField K p]
variable {K p}
end Defs
end ACris
end GroundTheory.PAdicHodge
end
end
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
theorem iterate_phiPlus_algebraMap (n : ℕ) (x : ACris K p) :
    (phiPlus K p)^[n] (algebraMap (ACris K p) (BCrisPlus K p) x) =
      algebraMap (ACris K p) (BCrisPlus K p) ((phi K p)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, phiPlus_algebraMap, Function.iterate_succ_apply']
end ACris
end GroundTheory.PAdicHodge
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
namespace GroundTheory.PAdicHodge
open _root_.WittVector
namespace ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := K) p
theorem theta_phi_iterate_eq_zero_of_mul_eq {y : BCrisPlus K p} {a : ACris K p} {k : ℕ}
    (hya : y * algebraMap (ACris K p) (BCrisPlus K p) ((p : ACris K p) ^ k) =
      algebraMap (ACris K p) (BCrisPlus K p) a)
    (hy : ∀ n : ℕ, θdR (iotaPlus K p ((phiPlus K p)^[n] y)) = 0) (n : ℕ) :
    theta K p ((phi K p)^[n] a) = 0 := by
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, ← thetaField_iotaPlus_algebraMap, ← iterate_phiPlus_algebraMap, ← hya,
    ← RingHom.coe_pow, map_mul, map_mul, map_mul, RingHom.coe_pow, hy n, zero_mul]
end ACris
end GroundTheory.PAdicHodge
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
set_option maxHeartbeats 1600000
theorem phiPlus_mem_span_periodT {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) {y : BCrisPlus K p}
    (hy : ∀ n : ℕ, θdR (iotaPlus K p ((phiPlus K p)^[n] y)) = 0) :
    phiPlus K p y ∈ Ideal.span {algebraMap (ACris K p) (BCrisPlus K p) (periodT hε)} := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (p : ACris K p)) y
  obtain ⟨k, hk⟩ := s.2
  simp only at hs
  rw [← hk] at hs
  have ha := theta_phi_iterate_eq_zero_of_mul_eq hs hy

  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (p_mul_phi_mem_span_mu hε hζ ha)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (mu_mem_span_periodT (K := K) hε hζ)
  have hpa : (p : ACris K p) * phi K p a = periodT hε * (c * w) := by
    rw [← hw, ← hc]; ring

  have h1 := congrArg (phiPlus K p) hs
  rw [map_mul, phiPlus_algebraMap, phiPlus_algebraMap, map_pow, map_natCast] at h1
  have hu : IsUnit (algebraMap (ACris K p) (BCrisPlus K p) ((p : ACris K p) ^ (k + 1))) :=
    IsLocalization.map_units (BCrisPlus K p)
      (⟨(p : ACris K p) ^ (k + 1), k + 1, rfl⟩ : Submonoid.powers (p : ACris K p))
  rw [Ideal.mem_span_singleton']
  refine ⟨algebraMap (ACris K p) (BCrisPlus K p) (c * w) * ↑hu.unit⁻¹, ?_⟩
  have h2 : phiPlus K p y * algebraMap (ACris K p) (BCrisPlus K p) ((p : ACris K p) ^ (k + 1)) =
      algebraMap (ACris K p) (BCrisPlus K p) (periodT hε) *
        algebraMap (ACris K p) (BCrisPlus K p) (c * w) := by
    rw [pow_succ, map_mul, ← mul_assoc, h1, ← map_mul, mul_comm (phi K p a), hpa, map_mul]
  calc algebraMap (ACris K p) (BCrisPlus K p) (c * w) * ↑hu.unit⁻¹ *
        algebraMap (ACris K p) (BCrisPlus K p) (periodT hε)
      = phiPlus K p y * algebraMap (ACris K p) (BCrisPlus K p) ((p : ACris K p) ^ (k + 1)) *
          ↑hu.unit⁻¹ := by rw [h2]; ring
    _ = phiPlus K p y := by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
end ACris
end GroundTheory.PAdicHodge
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ
set_option maxHeartbeats 1600000
theorem solution {y : BCrisPlus ℂ_[p] p}
    (hy : phiPlus ℂ_[p] p y = y) : ∃ q : ℚ_[p], y = algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (p : ACris ℂ_[p] p)) y
  obtain ⟨k, hk⟩ := s.2
  simp only at hs
  rw [← hk, map_pow, map_natCast] at hs
  have hφa : phi ℂ_[p] p a = a := by
    apply algebraMap_aCris_injective
    have h1 := congrArg (phiPlus ℂ_[p] p) hs
    rw [map_mul, map_pow, map_natCast, phiPlus_algebraMap, hy, hs] at h1
    exact h1.symm
  obtain ⟨q0, hq0⟩ := theta_mem_range_of_phi_eq hφa
  refine ⟨q0 / (p : ℚ_[p]) ^ k, ?_⟩
  set y' := y - algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (q0 / (p : ℚ_[p]) ^ k) with hy'_def
  have hy' : phiPlus ℂ_[p] p y' = y' := by rw [hy'_def, map_sub, hy, phiPlus_algebraMap_padic]
  have hθ : θdR (iotaPlus ℂ_[p] p y') = 0 := by
    have h1 := congrArg (fun z => θdR (iotaPlus ℂ_[p] p z)) hs
    simp only [map_mul, map_pow, map_natCast, thetaField_iotaPlus_algebraMap, hq0] at h1
    rw [hy'_def, map_sub, map_sub, iotaPlus_algebraMap_padic, thetaBDeRhamPlusField_algebraMap,
      sub_eq_zero]
    have hp0 : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
    apply mul_right_cancel₀ hp0
    rw [h1, map_div₀, map_pow, map_natCast, div_mul_cancel₀ _ hp0]
  have hall : ∀ n, θdR (iotaPlus ℂ_[p] p ((phiPlus ℂ_[p] p)^[n] y')) = 0 := fun n => by
    rw [Function.iterate_fixed hy' n, hθ]
  have hmem := phiPlus_mem_span_periodT hε hζ hall
  rw [hy'] at hmem
  obtain ⟨y'', hy''⟩ := Ideal.mem_span_singleton'.1 hmem
  have h2 : (p : BCrisPlus ℂ_[p] p) ^ 1 * phiPlus ℂ_[p] p y'' = y'' := by
    apply periodTPlus_mul_left_cancel hε hζ
    have h3 := congrArg (phiPlus ℂ_[p] p) hy''
    rw [map_mul, phiPlus_periodTPlus, hy', ← hy''] at h3
    rw [pow_one]
    linear_combination h3
  have h4 := eq_zero_of_p_pow_mul_phiPlus_eq le_rfl h2
  rw [h4, zero_mul] at hy''
  rw [← sub_eq_zero, ← hy'_def, ← hy'']
