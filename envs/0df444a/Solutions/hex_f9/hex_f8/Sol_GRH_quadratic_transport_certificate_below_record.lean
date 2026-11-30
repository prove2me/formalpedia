-- Prove2me | solution 1 for GRH.quadratic_transport_certificate_below_record
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T19:50:36.428573+00:00
-- url     : https://prove2.me/submissions/110a717b-2371-4317-8cbc-96d59201ac6d

import Definitions.hex_c2.hex_12.Def_GRH_UniformTransportRetuning
import Theorems.hex_69.hex_64.Thm_RH_Transport_Certificate_row_slope_bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open RH.Transport GRH.TransportRetuning

-- After clearing the positive count denominator, the endpoint inequality is
-- quadratic in δ. With y = 1/2 - x the leading coefficient and 4AC - B²
-- are positive throughout the physical interval.
private noncomputable def quadraticA (y : ℝ) : ℝ :=
  (10661398871063 / 45000000000000) +
    (10220069953009 / 16875000000000) * y +
    (14656130071063 / 33750000000000) * y ^ 2 +
    (625643953009 / 4218750000000) * y ^ 3

private noncomputable def quadraticB (y : ℝ) : ℝ :=
  (-9942830191787 / 54000000000000) +
    (-11801718644473 / 40500000000000) * y +
    (-158323478609 / 8100000000000) * y ^ 2

private noncomputable def quadraticC (y : ℝ) : ℝ :=
  (579543274639 / 16200000000000) +
    (266276639699 / 8100000000000) * y

private theorem discriminant_pos (y : ℝ) (hy : 0 ≤ y) :
    0 < 4 * quadraticA y * quadraticC y - (quadraticB y) ^ 2 := by
  have identity : 4 * quadraticA y * quadraticC y - (quadraticB y) ^ 2 =
    (783108939686743 / 2916000000000000000000000000) +
    (11491658058990508823037209 / 1093500000000000000000000000) * y +
    (162929925803008944994262401 / 3280500000000000000000000000) * y ^ 2 +
    (54892786822657549022330207 / 820125000000000000000000000) * y ^ 3 +
    (31359460838433869327251847 / 1640250000000000000000000000) * y ^ 4 := by
    unfold quadraticA quadraticB quadraticC
    ring
  rw [identity]
  positivity

private theorem denominator_pos {δ x : ℝ} (hdlo : 1 / 50 ≤ δ) (hdhi : δ ≤ 3 / 4)
    (hxhi : x ≤ 1 / 2) : 0 < Endpoint.countDenominator δ x := by
  unfold Endpoint.countDenominator
  exact add_pos
    (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))

private theorem endpoint_bound {δ x : ℝ}
    (hdlo : 1 / 50 ≤ δ) (hdhi : δ ≤ 3 / 4) (hxhi : x ≤ 1 / 2) :
    highExponent h δ x ≤ -cushion := by
  let y := 1 / 2 - x
  have hy : 0 ≤ y := sub_nonneg.mpr hxhi
  have hj := denominator_pos hdlo hdhi hxhi
  have hA : 0 < quadraticA y := by unfold quadraticA; positivity
  have hdisc := discriminant_pos y hy
  have complete : 4 * quadraticA y * (quadraticA y * δ ^ 2 + quadraticB y * δ + quadraticC y) =
      (2 * quadraticA y * δ + quadraticB y) ^ 2 +
        (4 * quadraticA y * quadraticC y - (quadraticB y) ^ 2) := by ring
  have hquad : 0 < quadraticA y * δ ^ 2 + quadraticB y * δ + quadraticC y := by
    apply (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * quadraticA y)).mp
    rw [complete]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hdisc
  have identity : (-highExponent h δ x - cushion) * Endpoint.countDenominator δ x =
      quadraticA y * δ ^ 2 + quadraticB y * δ + quadraticC y := by
    unfold highExponent rowSlope Certificate.rowSlope Endpoint.adaptiveCount
    dsimp only [y, quadraticA, quadraticB, quadraticC, boundary, h, ly, ell,
      Geometry.ell, TunedCandidate.boundaryAt, TunedCandidate.hAt, TunedCandidate.lyAt,
      p, b, TunedCandidate.b, cushion, TunedCandidate.cushion]
    field_simp [ne_of_gt hj]
    unfold Endpoint.countDenominator
    ring
  have hproduct : 0 < (-highExponent h δ x - cushion) * Endpoint.countDenominator δ x := by
    rwa [identity]
  linarith only [(mul_pos_iff_of_pos_right hj).mp hproduct]

private theorem intermediate_bound {δ x : ℝ} (hd0 : 0 ≤ δ) (hdhi : δ ≤ 3 / 4)
    (hxhi : x ≤ 1 / 2) : intermediateExponent δ x ≤ -cushion := by
  have hx : δ * x ≤ (3 / 8 : ℝ) := calc
    δ * x ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hxhi hd0
    _ ≤ 3 / 8 := by linarith
  norm_num [intermediateExponent, boundary, h, ly, ell, Geometry.ell, p, b, cushion,
    TunedCandidate.b, TunedCandidate.cushion, TunedCandidate.boundaryAt,
    TunedCandidate.hAt, TunedCandidate.lyAt]
  nlinarith only [hdhi, hx]

theorem solution :
    boundary = (4374785348997 / 5000000000000 : ℝ) ∧
    boundary < TunedCandidate.B ∧
    (∀ term : TunedCandidate.SideCondition, cushion < sideMargin term) ∧
    ∀ δ x : ℝ, 1 / 50 ≤ δ → δ ≤ 3 / 4 → 0 ≤ x → x ≤ 1 / 2 →
      TunedEndpoint.generalEndpointExponent p b δ x ≤ -cushion ∧
      intermediateExponent δ x ≤ -cushion ∧
      ∀ d : ℝ, d ≤ h + buffer →
        highExponent d δ x ≤ -(3 / 4000000000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [boundary, TunedCandidate.boundaryAt, ell, Geometry.ell, p]
  · norm_num [boundary, TunedCandidate.B, TunedCandidate.boundaryAt, ell, Geometry.ell,
      p, TunedCandidate.ell, TunedCandidate.p]
  · intro term
    cases term <;>
      norm_num [sideMargin, intermediateExponent, h, lx, ly, ell, boundary, p, b, buffer,
        cushion, Geometry.ell, TunedCandidate.b, TunedCandidate.hAt, TunedCandidate.lxAt,
        TunedCandidate.lyAt, TunedCandidate.boundaryAt, TunedCandidate.zeta,
        TunedCandidate.cushion, LocalBounds.goodTailDecay]
  · intro δ x hdlo hdhi hxlo hxhi
    have he := endpoint_bound hdlo hdhi hxhi
    refine ⟨?_, intermediate_bound (by linarith) hdhi hxhi, ?_⟩
    · have eqn : TunedEndpoint.generalEndpointExponent p b δ x = highExponent h δ x := by
        unfold TunedEndpoint.generalEndpointExponent highExponent rowSlope Certificate.rowSlope
        dsimp only [boundary, h, ly, ell, Geometry.ell, TunedCandidate.boundaryAt,
          TunedCandidate.hAt, TunedCandidate.lyAt, TunedEndpoint.adaptiveCount]
        ring
      rwa [eqn]
    · intro d hd
      obtain ⟨hs0,hs2⟩ := Certificate.row_slope_bounds hdlo hdhi hxlo hxhi
      have id : highExponent d δ x = highExponent h δ x + (d - h) * rowSlope δ x := by
        unfold highExponent
        ring
      change 0 ≤ rowSlope δ x at hs0
      change rowSlope δ x ≤ 2 at hs2
      have hm := mul_le_mul_of_nonneg_right (show d - h ≤ buffer by linarith) hs0
      have hb := mul_le_mul_of_nonneg_left hs2 (by norm_num [buffer, TunedCandidate.zeta] : 0 ≤ buffer)
      rw [id]
      norm_num [buffer, TunedCandidate.zeta, cushion, TunedCandidate.cushion] at hm hb he
      linarith only [hm, hb, he]
