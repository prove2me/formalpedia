-- Prove2me | solution 1 for P2M_GlobalTheory_FLam_____609491750281
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:23.704743+00:00
-- url     : https://prove2.me/submissions/f008758b-a249-41ac-ab84-173820d1177a

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxStep
import Definitions.hex_ee.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfFrameLiftTwistedFrobenius
import Theorems.hex_cd.hex_71.Thm_GlobalTheory_FLam_one_add_pow_of_sq
import Theorems.hex_da.hex_dc.Thm_GlobalTheory_FLam_frobenius_mu
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.FLam
namespace GlobalTheory.FLam
theorem _root_.solution {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} (F : BFrame ε) :
    F.σ F.τ = p * F.τ := by
  have tf : ∀ x : F.B, (p : F.B) * x = 0 → x = 0 := by
    intro x hx
    have h1 : (p : F.Q) * algebraMap F.B F.Q x = 0 := by
      rw [← map_natCast (algebraMap F.B F.Q), ← map_mul, hx, map_zero]
    have h2 := (F.frame.unit_p.mul_right_eq_zero).1 h1
    exact F.frame.inj (by rw [h2, map_zero])
  apply sub_eq_zero.1
  apply tf
  have e1 : (p : F.B) * F.σ F.τ = F.a (WittVector.frobenius (Sandwich.mu ε)) := by
    rw [← F.σ_a, ← F.p_τ, map_mul, map_natCast]
  have e2 : F.a (WittVector.frobenius (Sandwich.mu ε)) = p * (p * F.τ) := by
    have hsq : (p * F.τ) * (p * F.τ) = 0 := by
      rw [show (p : F.B) * F.τ * (p * F.τ) = p * p * (F.τ * F.τ) by ring, F.τ_sq, mul_zero]
    rw [frobenius_mu, map_sub, map_pow, map_add, map_one, ← F.p_τ, add_comm,
      one_add_pow_of_sq _ hsq]
    ring
  rw [mul_sub, e1, e2, sub_self]
end GlobalTheory.FLam
