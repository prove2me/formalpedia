-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.exists_theta_eq_sum_of_phi_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:46:44.284783+00:00
-- url     : https://prove2.me/submissions/5083037d-20da-43d2-a861-f9ed056df0b6

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Theorems.hex_6d.hex_b9.Thm_GroundTheory_PAdicHodge_ACris_phi_iterate_algebraMap
import Theorems.hex_45.hex_56.Thm_GroundTheory_PAdicHodge_ACris_exists_phi_iterate_eq
import Theorems.hex_47.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_theta_algebraMap
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_be.hex_d3.Thm_GroundTheory_PAdicHodge_WittVector_dvd_sub_sum_teichmullerSeries
import Theorems.hex_86.hex_dc.Thm_GroundTheory_PAdicHodge_WittVector_frobeniusEquiv_pow_teichmuller
import Theorems.hex_8c.hex_17.Thm_GroundTheory_PAdicHodge_WittVector_teichmullerSeries_coeff_eq
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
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
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {y : ACris K p} {N : ℕ} (hN : 1 ≤ N)
    (hy : (phi K p)^[N] y = y) {m : ℕ} (hm : 1 ≤ m) :
    ∃ c : ℕ → normInteger K, ∀ j : ℕ, ∃ e : normInteger K,
      (theta K p y : K) = ∑ i ∈ Finset.range m, (p : K) ^ i * ((c i : K)) ^ p ^ (N * j) +
        (p : K) ^ m * (e : K) := by
  have hfix : ∀ j, (phi K p)^[N * j] y = y := fun j => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hy j
  obtain ⟨w, z, e⟩ := exists_phi_iterate_eq (N * m) y
  rw [hfix m] at e
  set z' := (p : ACris K p) ^ (N * m - m) * z
  have e' : y = algebraMap (AInf K p) (ACris K p) w + (p : ACris K p) ^ m * z' := by
    rw [e, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left m hN)]
  set a : ℕ → 𝒪♭ := fun n => ((_root_.frobeniusEquiv 𝒪♭ p).symm ^ n) (w.coeff n)
  have hw : WittVector.teichmullerSeries a = w := WittVector.teichmullerSeries_coeff_eq w
  obtain ⟨w'', hw''⟩ := WittVector.dvd_sub_sum_teichmullerSeries a (m - 1)
  rw [hw, Nat.sub_add_cancel hm] at hw''
  have hIic : Finset.Iic (m - 1) = Finset.range m := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_range]; omega
  rw [hIic] at hw''
  refine ⟨fun i => PreTilt.untilt (a i), fun j => ?_⟩
  set n := N * j

  have hyn : y = algebraMap (AInf K p) (ACris K p) ((φ ^ n) w) +
      (p : ACris K p) ^ m * ((phi K p ^ n) z') := by
    conv_lhs => rw [← hfix j, ← RingHom.coe_pow, e']
    rw [map_add, map_mul, map_pow, map_natCast, RingHom.coe_pow, phi_iterate_algebraMap]
  have hwn : (φ ^ n) w = ∑ i ∈ Finset.range m, teichmuller p (a i ^ p ^ n) * (p : AInf K p) ^ i +
      (p : AInf K p) ^ m * (φ ^ n) w'' := by
    have hw2 : w = ∑ i ∈ Finset.range m, teichmuller p (a i) * (p : AInf K p) ^ i +
        (p : AInf K p) ^ m * w'' := by rw [← hw'']; ring
    conv_lhs => rw [hw2]
    rw [map_add, map_sum, map_mul, map_pow, map_natCast]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_natCast, WittVector.frobeniusEquiv_pow_teichmuller]
  refine ⟨θ ((φ ^ n) w'') + theta K p ((phi K p ^ n) z'), ?_⟩
  conv_lhs => rw [hyn]
  rw [map_add, map_mul, map_pow, map_natCast, theta_algebraMap, hwn, map_add, map_sum, map_mul,
    map_pow, map_natCast]
  simp only [map_mul, map_pow, map_natCast, fontaineTheta_teichmuller]
  push_cast
  ring_nf
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
end GroundTheory.PAdicHodge.ACris
