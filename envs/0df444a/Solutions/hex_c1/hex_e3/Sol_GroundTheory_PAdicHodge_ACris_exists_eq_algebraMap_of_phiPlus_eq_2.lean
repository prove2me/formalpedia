-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.exists_eq_algebraMap_of_phiPlus_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:28:51.71176+00:00
-- url     : https://prove2.me/submissions/975ed848-716f-49be-89e9-e1bcaa7fe7e8

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Theorems.hex_c6.hex_39.Thm_GroundTheory_PAdicHodge_ACris_theta_mem_range_of_phi_eq
import Theorems.hex_f3.hex_c9.Thm_GroundTheory_PAdicHodge_ACris_eq_zero_of_p_pow_mul_phiPlus_eq
import Theorems.hex_05.hex_0a.Thm_GroundTheory_PAdicHodge_ACris_periodTPlus_mul_left_cancel
import Theorems.hex_0b.hex_96.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_aCris_injective
import Theorems.hex_e8.hex_fe.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_periodTPlus
import Theorems.hex_fb.hex_0d.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iotaPlus_algebraMap
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Definitions.hex_e0.hex_3f.Def_GroundTheory_PAdicHodge_FontaineLemmaPhi
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Theorems.hex_8d.hex_f1.Thm_GroundTheory_PAdicHodge_ACris_mu_mem_span_periodT
import Theorems.hex_f3.hex_93.Thm_GroundTheory_PAdicHodge_ACris_p_mul_phi_mem_span_mu

/- Private copy of GroundTheory.PAdicHodge.ACris.iterate_phiPlus_algebraMap with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := K) p
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.iterate_phiPlus_algebraMap (n : ℕ) (x : ACris K p) :
    (phiPlus K p)^[n] (algebraMap (ACris K p) (BCrisPlus K p) x) =
      algebraMap (ACris K p) (BCrisPlus K p) ((phi K p)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, phiPlus_algebraMap, Function.iterate_succ_apply']
end GroundTheory.PAdicHodge.ACris
end

/- Private copy of GroundTheory.PAdicHodge.ACris.theta_phi_iterate_eq_zero_of_mul_eq with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := K) p
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.theta_phi_iterate_eq_zero_of_mul_eq {y : BCrisPlus K p} {a : ACris K p} {k : ℕ}
    (hya : y * algebraMap (ACris K p) (BCrisPlus K p) ((p : ACris K p) ^ k) =
      algebraMap (ACris K p) (BCrisPlus K p) a)
    (hy : ∀ n : ℕ, θdR (iotaPlus K p ((phiPlus K p)^[n] y)) = 0) (n : ℕ) :
    theta K p ((phi K p)^[n] a) = 0 := by
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, ← thetaField_iotaPlus_algebraMap, ← iterate_phiPlus_algebraMap, ← hya,
    ← RingHom.coe_pow, map_mul, map_mul, map_mul, RingHom.coe_pow, hy n, zero_mul]
end GroundTheory.PAdicHodge.ACris
end

/- Private copy of GroundTheory.PAdicHodge.ACris.phiPlus_mem_span_periodT with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := K) p
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.phiPlus_mem_span_periodT {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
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
end GroundTheory.PAdicHodge.ACris
end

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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {y : BCrisPlus ℂ_[p] p}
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
end GroundTheory.PAdicHodge.ACris
