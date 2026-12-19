-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_eq_algebraMap_mul_pow_of_phiPlus_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:32:48.104655+00:00
-- url     : https://prove2.me/submissions/400a3b48-153c-40cc-9ba3-aba88960390e

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Theorems.hex_05.hex_0a.Thm_GroundTheory_PAdicHodge_ACris_periodTPlus_mul_left_cancel
import Theorems.hex_ad.hex_5e.Thm_GroundTheory_PAdicHodge_ACris_iterate_phiPlus_eq_pow_mul
import Theorems.hex_c1.hex_e3.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_algebraMap_of_phiPlus_eq
import Theorems.hex_65.hex_03.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_periodTPlus
import Theorems.hex_e8.hex_fe.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_periodTPlus
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero
import Theorems.hex_77.hex_d4.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_fontaineT
import Definitions.hex_e0.hex_3f.Def_GroundTheory_PAdicHodge_FontaineLemmaPhi
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Theorems.hex_fb.hex_0d.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iotaPlus_algebraMap
import Theorems.hex_8d.hex_f1.Thm_GroundTheory_PAdicHodge_ACris_mu_mem_span_periodT
import Theorems.hex_f3.hex_93.Thm_GroundTheory_PAdicHodge_ACris_p_mul_phi_mem_span_mu
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap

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
include hζ
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (n : ℕ) : ∀ {y : BCrisPlus ℂ_[p] p},
    phiPlus ℂ_[p] p y = (p : BCrisPlus ℂ_[p] p) ^ n * y →
    iotaPlus ℂ_[p] p y ∈ Ideal.span {fontaineT ε hε ^ n} →
    ∃ q : ℚ_[p], y = algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q * periodTPlus hε ^ n := by
  induction n with
  | zero =>
    intro y hy _
    obtain ⟨q, hq⟩ := exists_eq_algebraMap_of_phiPlus_eq hε hζ (by rw [hy, pow_zero, one_mul])
    exact ⟨q, by rw [hq, pow_zero, mul_one]⟩
  | succ n ih =>
    intro y hy hι
    have hθ0 : θdR (iotaPlus ℂ_[p] p y) = 0 := by
      have hT : fontaineT ε hε ^ (n + 1) ∈ RingHom.ker θdR := by
        rw [← IsPerfectoidField.maximalIdeal_bDeRhamPlus, maximalIdeal_eq_span_fontaineT hε hζ]
        exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ n.succ_pos
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hι
      rw [← hd, map_mul, RingHom.mem_ker.1 hT, mul_zero]
    have hall : ∀ k, θdR (iotaPlus ℂ_[p] p ((phiPlus ℂ_[p] p)^[k] y)) = 0 := fun k => by
      rw [iterate_phiPlus_eq_pow_mul hy k, map_mul, map_mul, hθ0, mul_zero]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (phiPlus_mem_span_periodT hε hζ hall)
    set y1 := Ring.inverse (p : BCrisPlus ℂ_[p] p) ^ (n + 1) * w with hy1_def
    have hinv : Ring.inverse (p : BCrisPlus ℂ_[p] p) ^ (n + 1) * (p : BCrisPlus ℂ_[p] p) ^ (n + 1) =
        1 := by
      rw [← mul_pow, Ring.inverse_mul_cancel _ isUnit_p_bCrisPlus, one_pow]
    have hyt : y = periodTPlus hε * y1 := by
      calc y = Ring.inverse (p : BCrisPlus ℂ_[p] p) ^ (n + 1) * ((p : BCrisPlus ℂ_[p] p) ^ (n + 1) * y) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = Ring.inverse (p : BCrisPlus ℂ_[p] p) ^ (n + 1) * (w * periodTPlus hε) := by rw [← hy, hw]
        _ = periodTPlus hε * y1 := by rw [hy1_def]; ring
    have hy1 : phiPlus ℂ_[p] p y1 = (p : BCrisPlus ℂ_[p] p) ^ n * y1 := by
      apply isUnit_p_bCrisPlus.mul_left_cancel
      apply periodTPlus_mul_left_cancel hε hζ
      have h3 := congrArg (phiPlus ℂ_[p] p) hyt
      rw [map_mul, phiPlus_periodTPlus, hy] at h3
      rw [hyt] at h3
      linear_combination -h3
    have hι1 : iotaPlus ℂ_[p] p y1 ∈ Ideal.span {fontaineT ε hε ^ n} := by
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hι
      rw [hyt, map_mul, iotaPlus_periodTPlus] at hd
      rw [Ideal.mem_span_singleton']
      refine ⟨d, mul_left_cancel₀ (fontaineT_ne_zero hε hζ) ?_⟩
      rw [← hd]
      ring
    obtain ⟨q, hq⟩ := ih hy1 hι1
    exact ⟨q, by rw [hyt, hq]; ring⟩
end GroundTheory.PAdicHodge.ACris
