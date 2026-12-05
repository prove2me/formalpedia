-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_inputs_03
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:17:57.34813+00:00
-- url     : https://prove2.me/submissions/7b83af0a-8eb0-49f7-bcde-c2e6dce426cf

import Definitions.hex_cb.hex_67.Def_Hlawka300BridgePositiveStationaryCommon
import Theorems.hex_da.hex_74.Thm_Hlawka290_bridge_stationary_row_floor

set_option Elab.async false

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem anchorFacts :
    (110347/100000 : ℝ)<cyclicRatio (303/100 : ℝ) (86651/100000 : ℝ) ∧
    scalarEnvelope (303/100 : ℝ) (829489/1000000 : ℝ)<cyclicRatio (303/100 : ℝ) (86651/100000 : ℝ) ∧
    (695879/1000000 : ℝ)*(3:ℝ)^(1/(303/100 : ℝ))≤1 := by
  let v0 : ℝ := (303/100 : ℝ)
  have h0 : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (303/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86651/100000 : ℝ)
  have h8 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v10 : ℝ := (13349/100000 : ℝ)
  have h10 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13349/100000:ℚ)
  let v12 : ℝ := (113349/100000 : ℝ)
  have h12 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113349/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (829489/1000000 : ℝ)
  have h16 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (829489/1000000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6478193926573/10000000000000:ℚ), (404887120411/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6478193926573,6478193926576)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6478193926573,6478193926576)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(11196432481/5000000000000:ℚ), (4478572993/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (22392864962,22392864965)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (22392864962,22392864965)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(1418849139177/2500000000000:ℚ), (5675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (5675396556708,5675396556711)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (5675396556708,5675396556711)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26478193926573/10000000000000:ℚ), (1654887120411/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(11196432481/2500000000000:ℚ), (4478572993/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(40862877893249/5000000000000:ℚ), (81725755786507/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(3918849139177/2500000000000:ℚ), (15675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(3918849139177/5000000000000:ℚ), (1959424569589/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13790090459787/10000000000000:ℚ), (13790090459791/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26478193926573/10000000000000:ℚ) (13790090459787,13790090459790)) (right:=powerIntervalFromScaled (1654887120411/625000000000:ℚ) (13790090459788,13790090459791)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5000904620437/2500000000000:ℚ), (2500452310219/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40862877893249/5000000000000:ℚ) (20003618481748,20003618481751)) (right:=powerIntervalFromScaled (81725755786507/10000000000000:ℚ) (20003618481749,20003618481752)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(1845477361181/2000000000000:ℚ), (9227386805909/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3918849139177/5000000000000:ℚ) (9227386805905,9227386805908)) (right:=powerIntervalFromScaled (1959424569589/2500000000000:ℚ) (9227386805906,9227386805909)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14505792068641/10000000000000:ℚ), (14505792068649/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(8144294283969/5000000000000:ℚ), (16288588567943/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(2714764761323/5000000000000:ℚ), (678691190331/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3937268967507/10000000000000:ℚ), (3937268967511/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5494207931351/10000000000000:ℚ), (5494207931359/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(772613194091/10000000000000:ℚ), (154522638819/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6062731032489/10000000000000:ℚ), (6062731032493/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(5517384041733/5000000000000:ℚ), (11034768083491/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(170511/1000000:ℚ), (170511/1000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(772613194091/5000000000000:ℚ), (154522638819/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11034693770647/10000000000000:ℚ), (2206938754141/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5517384041733/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2206938754141/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14370297548229/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86651/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num] using ((by norm_num : (110347/100000 : ℝ)<(5517384041733/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2206938754141/2000000000000 : ℝ)<(5517384041733/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(695879/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCell0 (p : ℝ) (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ)) :
    0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86651/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86651/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86651/100000 : ℝ) := by
  have hpI : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86651/100000 : ℝ)
  have h6 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v8 : ℝ := (13349/100000 : ℝ)
  have h8 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13349/100000:ℚ)
  let v10 : ℝ := (113349/100000 : ℝ)
  have h10 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113349/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(25/76:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (829489/1000000 : ℝ)
  have h14 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (829489/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/303 : ℝ)
  have h18 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/303:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23028:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3234459255671/5000000000000:ℚ), (404887120411/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6468918511342,6478193926576)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6468918511342,6478193926576)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(21946443357/10000000000000:ℚ), (4478572993/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (21946443357,22392864965)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (21946443357,22392864965)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(40840485028287/5000000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,82249106132487)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(1132959314673/2000000000000:ℚ), (5675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (5664796573365,5675396556711)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (5664796573365,5675396556711)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13234459255671/5000000000000:ℚ), (1654887120411/625000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(21946443357/5000000000000:ℚ), (4478572993/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(10215607867911/1250000000000:ℚ), (82293891862417/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(3132959314673/2000000000000:ℚ), (15675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(3916199143341/5000000000000:ℚ), (1959424569589/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13773932789901/10000000000000:ℚ), (13790090459791/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13234459255671/5000000000000:ℚ) (13773932789901,13788495974715)) (right:=powerIntervalFromScaled (1654887120411/625000000000:ℚ) (13775520351128,13790090459791)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(4989494200143/2500000000000:ℚ), (5012351595609/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10215607867911/1250000000000:ℚ) (19957976800572,20003546357091)) (right:=powerIntervalFromScaled (82293891862417/10000000000000:ℚ) (20003581669872,20049406382436)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9225327024433/10000000000000:ℚ), (9229827809083/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3916199143341/5000000000000:ℚ) (9225327024433,9227774259353)) (right:=powerIntervalFromScaled (1959424569589/2500000000000:ℚ) (9227386805906,9229827809083)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7236347309963/5000000000000:ℚ), (7278025342601/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14353168428809/10000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14370297548229)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(1626917288237/1000000000000:ℚ), (16288588567943/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(84735275429/156250000000:ℚ), (678691190331/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(786515163663/2000000000000:ℚ), (788377525209/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2721974657399/5000000000000:ℚ), (2763652690037/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(770172190917/10000000000000:ℚ), (774672975567/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-716408146061/5000000000000:ℚ), (-1432816292121/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86651, 50000, -1⟩ ⟨86651, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-928206180153/10000000000000:ℚ), (-185375436709/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-1410873393833/5000000000000:ℚ), (-2808437866141/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-21321209527/200000000000:ℚ), (-106066066059/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9733860652641/10000000000000:ℚ), (973736430559/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13234459255671, 10000000000000, 1⟩ ⟨1654887120411, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-540171239097/500000000000:ℚ), (-10794521313231/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4027457420629/2000000000000:ℚ), (-2517160887893/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13349, 12500, -3⟩ ⟨13349, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-45093155087/10000000000000:ℚ), (-44194183077/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-45093155087/5000000000000:ℚ), (-44194183077/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(56616934100111/10000000000000:ℚ), (28505368009657/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(56526747789937/10000000000000:ℚ), (1423058691329/250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(171276045803509/10000000000000:ℚ), (173043936865607/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(20812728858401/10000000000000:ℚ), (2117396476831/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2625966478209/1250000000000:ℚ), (21077117939811/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨10215607867911, 10000000000000, 3⟩ ⟨82293891862417, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-26438908141/1000000000000:ℚ), (83116471319/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(182698104741/10000000000000:ℚ), (191601573451/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(574779319/80000000000:ℚ), (4720449197/625000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(39113368497/10000000000000:ℚ), (41746182789/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1211622474791/2000000000000:ℚ), (1213484836337/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(547982564759/625000000000:ℚ), (8831773391723/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10530132231821/10000000000000:ℚ), (5484828862289/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(9232526188231/10000000000000:ℚ), (1211019140103/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(1158954944591/1250000000000:ℚ), (9729899303613/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(23153581361/78125000000:ℚ), (152755523823/500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15173984096757/5000000000000:ℚ), (32830704297659/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-934727152201/5000000000000:ℚ), (-1869454304401/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨829489, 500000, -1⟩ ⟨829489, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-530494726107/5000000000000:ℚ), (-1059007833763/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3225407934731/10000000000000:ℚ), (-3208793736301/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(203/100:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6829260633191/10000000000000:ℚ), (3421019782487/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (6829260633191,6842039564974)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (6829260633191,6842039564974)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3225407934731/10000000000000:ℚ), (-3208793736301/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(3916199143341/2500000000000:ℚ), (1959424569589/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-1029508401091/5000000000000:ℚ), (-20470255567/100000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-1221581676473/5000000000000:ℚ), (-609099721703/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨3916199143341, 2500000000000, -1⟩ ⟨1959424569589, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(37738208463/1000000000000:ℚ), (198068898123/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(170511/1000000:ℚ), (170511/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(1573019736263/10000000000000:ℚ), (314757433911/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(59362946723/10000000000000:ℚ), (62343658111/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(59362946723/10000000000000:ℚ), (62343658111/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(29658260183/5000000000000:ℚ), (15002955477/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(29658260183/2500000000000:ℚ), (15002955477/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(989187543981/2000000000000:ℚ), (5255168183023/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (829489/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7278025342601/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9229827809083/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15173984096757/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(5255168183023/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(829489/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7278025342601/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9229827809083/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15173984096757/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (5255168183023/10000000000000 : ℝ)≤(15173984096757/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300Noncyclic303d100To76d25 (p : ℝ) (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ)) :
    1<affineFrameK (303/100 : ℝ) (110347/100000 : ℝ) (0 : ℝ) p ∧ affineFrameK (303/100 : ℝ) (110347/100000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (695879/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (303/100 : ℝ) (76/25 : ℝ),
      0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86651/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86651/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86651/100000 : ℝ) := by
    intro x hx
    exact rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFacts.1 anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(303/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(695879/1000000 : ℝ))).trans anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private theorem cyclicSlopeBound0 (t : ℝ) (htI : (⟨(1/2:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-2614134365931/10000000000000:ℚ), (-69289462583/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(151977335533/1250000000000:ℚ), (25609376357/80000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (1215818684264,1215818684267)) (right:=powerIntervalFromScaled (11/16:ℚ) (3201172044622,3201172044625)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(2651977335533/1250000000000:ℚ), (185609376357/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6403595405079/5000000000000:ℚ), (13189657790811/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2651977335533/1250000000000:ℚ) (12807190810158,12807190810161)) (right:=powerIntervalFromScaled (185609376357/80000000000:ℚ) (13189657790808,13189657790811)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(291302402127/10000000000000:ℚ), (1215818684267/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (291302402127,291302402130)) (right:=powerIntervalFromScaled (1/2:ℚ) (1215818684264,1215818684267)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(291302402127/5000000000000:ℚ), (1215818684267/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41415855468369/5000000000000:ℚ), (84680743501021/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5011622778301/2500000000000:ℚ), (10096301879997/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41415855468369/5000000000000:ℚ) (20046491113204,20046491113207)) (right:=powerIntervalFromScaled (84680743501021/10000000000000:ℚ) (20192603759991,20192603759994)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(2431637368529/10000000000000:ℚ), (2328125123363/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (2431637368529,2431637368532)) (right:=powerIntervalFromScaled (11/16:ℚ) (4656250246723,4656250246726)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(16565552117351/10000000000000:ℚ), (1759042760063/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6403595405079/5000000000000:ℚ) (16565552117351,16565552117354)) (right:=powerIntervalFromScaled (13189657790811/10000000000000:ℚ) (17590427600627,17590427600630)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1382363990083/10000000000000:ℚ), (2810802932339/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/2:ℚ), (-5/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/2 : ℝ)
  have h46 : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/2:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(2431637368529/10000000000000:ℚ), (607909342133/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (2431637368529,2431637368532)) (right:=powerIntervalFromScaled (1/2:ℚ) (2431637368529,2431637368532)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-607909342133/2500000000000:ℚ), (-2431637368529/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/2 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-607909342133/2500000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/16 : ℝ)
  have h58 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(932167686809/10000000000000:ℚ), (233041921703/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (932167686809,932167686812)) (right:=powerIntervalFromScaled (5/16:ℚ) (932167686809,932167686812)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-233041921703/2500000000000:ℚ), (-932167686809/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/16 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-932167686809/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/2 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-607909342133/2500000000000:ℚ), (-932167686809/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-607909342133/1250000000000:ℚ), (-932167686809/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(10329951320279/2500000000000:ℚ), (41936515224851/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5011622778301/2500000000000:ℚ) (41319805281116,41319805281119)) (right:=powerIntervalFromScaled (10096301879997/5000000000000:ℚ) (41936515224848,41936515224851)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-1176983943651/10000000000000:ℚ), (-444561347937/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1678134589401/10000000000000:ℚ), (3412202327743/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-1302897685943/10000000000000:ℚ), (-492120520939/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(108512755517/500000000000:ℚ), (2357550006843/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-2614134365931/10000000000000:ℚ), (-69289462583/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound0 (t : ℝ) (htI : (⟨(11/16:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(50081713417/5000000000000:ℚ), (20032685369/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1600586022311/5000000000000:ℚ), (25609376357/80000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3201172044622,3201172044625)) (right:=powerIntervalFromScaled (11/16:ℚ) (3201172044622,3201172044625)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(11600586022311/5000000000000:ℚ), (185609376357/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1648707223851/1250000000000:ℚ), (13189657790811/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11600586022311/5000000000000:ℚ) (13189657790808,13189657790811)) (right:=powerIntervalFromScaled (185609376357/80000000000:ℚ) (13189657790808,13189657790811)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(291302402127/10000000000000:ℚ), (29130240213/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (291302402127,291302402130)) (right:=powerIntervalFromScaled (5/16:ℚ) (291302402127,291302402130)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(291302402127/5000000000000:ℚ), (29130240213/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41415855468369/5000000000000:ℚ), (82831710936747/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5011622778301/2500000000000:ℚ), (20046491113207/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41415855468369/5000000000000:ℚ) (20046491113204,20046491113207)) (right:=powerIntervalFromScaled (82831710936747/10000000000000:ℚ) (20046491113204,20046491113207)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16011716971729/10000000000000:ℚ), (16011716971733/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11095532366247/5000000000000:ℚ), (11095532366249/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-6179347760769/10000000000000:ℚ), (-6179347760761/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(21/16:ℚ), (21/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(18838533562811/10000000000000:ℚ), (294352086919/156250000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(6279511187603/10000000000000:ℚ), (3139755593803/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(50081713417/5000000000000:ℚ), (20032685369/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip0 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (1/2 : ℝ)≤t) (hhi : t≤(11/16 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (1/2 : ℝ) (11/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound0 (11/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (50081713417/5000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (11/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(1/2 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound0 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(-69289462583/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound1 (t : ℝ) (htI : (⟨(11/16:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-1463714867181/10000000000000:ℚ), (-1125548697/100000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1600586022311/5000000000000:ℚ), (590189807851/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3201172044622,3201172044625)) (right:=powerIntervalFromScaled (25/32:ℚ) (4721518462805,4721518462808)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(11600586022311/5000000000000:ℚ), (3090189807851/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1648707223851/1250000000000:ℚ), (13467935685809/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11600586022311/5000000000000:ℚ) (13189657790808,13189657790811)) (right:=powerIntervalFromScaled (3090189807851/1250000000000:ℚ) (13467935685806,13467935685809)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1970026659/200000000000:ℚ), (29130240213/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (98501332950,98501332953)) (right:=powerIntervalFromScaled (5/16:ℚ) (291302402127,291302402130)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1970026659/100000000000:ℚ), (29130240213/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(5152881799899/625000000000:ℚ), (82831710936747/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20015745216337/10000000000000:ℚ), (20046491113207/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5152881799899/625000000000:ℚ) (20015745216337,20015745216340)) (right:=powerIntervalFromScaled (82831710936747/10000000000000:ℚ) (20046491113204,20046491113207)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(4656250246723/10000000000000:ℚ), (3021771816197/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (4656250246723,4656250246726)) (right:=powerIntervalFromScaled (25/32:ℚ) (6043543632391,6043543632394)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(17590427600619/10000000000000:ℚ), (18355833469613/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1648707223851/1250000000000:ℚ) (17590427600619,17590427600622)) (right:=powerIntervalFromScaled (13467935685809/10000000000000:ℚ) (18355833469610,18355833469613)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(2536659669761/10000000000000:ℚ), (429462529963/1250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/16:ℚ), (-7/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/16 : ℝ)
  have h46 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(932167686809/10000000000000:ℚ), (233041921703/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (932167686809,932167686812)) (right:=powerIntervalFromScaled (5/16:ℚ) (932167686809,932167686812)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-233041921703/2500000000000:ℚ), (-932167686809/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/16 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-233041921703/2500000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (7/32 : ℝ)
  have h58 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(450291807779/10000000000000:ℚ), (225145903891/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (450291807779,450291807782)) (right:=powerIntervalFromScaled (7/32:ℚ) (450291807779,450291807782)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-225145903891/5000000000000:ℚ), (-450291807779/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-7/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-450291807779/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-7/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-233041921703/2500000000000:ℚ), (-450291807779/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-233041921703/1250000000000:ℚ), (-450291807779/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(10297656658203/2500000000000:ℚ), (41319805281131/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20015745216337/10000000000000:ℚ) (41190626632812,41190626632815)) (right:=powerIntervalFromScaled (20046491113207/10000000000000:ℚ) (41319805281128,41319805281131)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-90522311799/2000000000000:ℚ), (-217954467459/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(3079403372703/10000000000000:ℚ), (260675166437/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-501031943577/10000000000000:ℚ), (-241271236387/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(332067460909/1000000000000:ℚ), (4671834606569/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-1463714867181/10000000000000:ℚ), (-1125548697/100000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound1 (t : ℝ) (htI : (⟨(25/32:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(11740119879/5000000000000:ℚ), (2348023977/1000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(944303692561/2000000000000:ℚ), (590189807851/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (4721518462805,4721518462808)) (right:=powerIntervalFromScaled (25/32:ℚ) (4721518462805,4721518462808)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(4944303692561/2000000000000:ℚ), (3090189807851/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6733967842903/5000000000000:ℚ), (13467935685809/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4944303692561/2000000000000:ℚ) (13467935685806,13467935685809)) (right:=powerIntervalFromScaled (3090189807851/1250000000000:ℚ) (13467935685806,13467935685809)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1970026659/200000000000:ℚ), (98501332953/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (98501332950,98501332953)) (right:=powerIntervalFromScaled (7/32:ℚ) (98501332950,98501332953)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1970026659/100000000000:ℚ), (98501332953/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(5152881799899/625000000000:ℚ), (82446108798393/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20015745216337/10000000000000:ℚ), (20015745216341/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5152881799899/625000000000:ℚ) (20015745216337,20015745216340)) (right:=powerIntervalFromScaled (82446108798393/10000000000000:ℚ) (20015745216338,20015745216341)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16349535205141/10000000000000:ℚ), (3269907041029/2000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(1107851481979/500000000000:ℚ), (11078514819793/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1161498886889/2000000000000:ℚ), (-1161498886887/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(39/32:ℚ), (39/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1749292402261/1000000000000:ℚ), (3498584804523/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5830974674203/10000000000000:ℚ), (1166194934841/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(11740119879/5000000000000:ℚ), (2348023977/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip1 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (11/16 : ℝ)≤t) (hhi : t≤(25/32 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (11/16 : ℝ) (25/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound1 (25/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (11740119879/5000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (25/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(11/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound1 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(-1125548697/100000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound2 (t : ℝ) (htI : (⟨(25/32:ℚ), (53/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-735821302231/10000000000000:ℚ), (-1631098739/400000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(11/64:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/64:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(944303692561/2000000000000:ℚ), (5636526104253/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (4721518462805,4721518462808)) (right:=powerIntervalFromScaled (53/64:ℚ) (5636526104250,5636526104253)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(4944303692561/2000000000000:ℚ), (25636526104253/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6733967842903/5000000000000:ℚ), (340747876851/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4944303692561/2000000000000:ℚ) (13467935685806,13467935685809)) (right:=powerIntervalFromScaled (25636526104253/10000000000000:ℚ) (13629915074037,13629915074040)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1892808307/400000000000:ℚ), (98501332953/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (47320207675,47320207678)) (right:=powerIntervalFromScaled (7/32:ℚ) (98501332950,98501332953)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1892808307/200000000000:ℚ), (98501332953/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41171873273917/5000000000000:ℚ), (82446108798393/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10003783591767/5000000000000:ℚ), (20015745216341/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41171873273917/5000000000000:ℚ) (20007567183534,20007567183537)) (right:=powerIntervalFromScaled (82446108798393/10000000000000:ℚ) (20015745216338,20015745216341)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6043543632391/10000000000000:ℚ), (3403185572379/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (6043543632391,6043543632394)) (right:=powerIntervalFromScaled (53/64:ℚ) (6806371144755,6806371144758)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(18355833469601/10000000000000:ℚ), (470225345591/250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6733967842903/5000000000000:ℚ) (18355833469601,18355833469604)) (right:=powerIntervalFromScaled (340747876851/250000000000:ℚ) (18809013823637,18809013823640)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(642622062917/2000000000000:ℚ), (1854007652671/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-7/32:ℚ), (-11/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/32 : ℝ)
  have h46 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(450291807779/10000000000000:ℚ), (225145903891/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (450291807779,450291807782)) (right:=powerIntervalFromScaled (7/32:ℚ) (450291807779,450291807782)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-225145903891/5000000000000:ℚ), (-450291807779/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-7/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-225145903891/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (11/64 : ℝ)
  have h58 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(55063514387/2000000000000:ℚ), (137658785969/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (275317571935,275317571938)) (right:=powerIntervalFromScaled (11/64:ℚ) (275317571935,275317571938)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-137658785969/5000000000000:ℚ), (-55063514387/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-11/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-55063514387/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-7/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-11/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-225145903891/5000000000000:ℚ), (-55063514387/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-225145903891/2500000000000:ℚ), (-55063514387/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(4115630140959/1000000000000:ℚ), (321801770569/78125000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10003783591767/5000000000000:ℚ) (41156301409590,41156301409593)) (right:=powerIntervalFromScaled (20015745216341/10000000000000:ℚ) (41190626632829,41190626632832)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-218820346999/10000000000000:ℚ), (-33419930023/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(3900587397493/10000000000000:ℚ), (4501382260073/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-242229747721/10000000000000:ℚ), (-147980776547/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(101214204351/250000000000:ℚ), (2371806003897/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-735821302231/10000000000000:ℚ), (-1631098739/400000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound2 (t : ℝ) (htI : (⟨(53/64:ℚ), (53/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(4901399947/10000000000000:ℚ), (4901399959/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(22546104417/40000000000:ℚ), (5636526104253/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (5636526104250,5636526104253)) (right:=powerIntervalFromScaled (53/64:ℚ) (5636526104250,5636526104253)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(102546104417/40000000000:ℚ), (25636526104253/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3407478768509/2500000000000:ℚ), (340747876851/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (102546104417/40000000000:ℚ) (13629915074036,13629915074039)) (right:=powerIntervalFromScaled (25636526104253/10000000000000:ℚ) (13629915074037,13629915074040)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1892808307/400000000000:ℚ), (23660103839/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (47320207675,47320207678)) (right:=powerIntervalFromScaled (11/64:ℚ) (47320207675,47320207678)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1892808307/200000000000:ℚ), (23660103839/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41171873273917/5000000000000:ℚ), (82343746547843/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10003783591767/5000000000000:ℚ), (20007567183537/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41171873273917/5000000000000:ℚ) (20007567183534,20007567183537)) (right:=powerIntervalFromScaled (82343746547843/10000000000000:ℚ) (20007567183534,20007567183537)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(4136542925819/2500000000000:ℚ), (8273085851641/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(5536994180207/2500000000000:ℚ), (346062136263/156250000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1400451254389/2500000000000:ℚ), (-2800902508773/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(75/64:ℚ), (75/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1682011925251/1000000000000:ℚ), (3364023850503/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5606706417503/10000000000000:ℚ), (1121341283501/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(4901399947/10000000000000:ℚ), (4901399959/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip2 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (25/32 : ℝ)≤t) (hhi : t≤(53/64 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (25/32 : ℝ) (53/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound2 (53/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (4901399947/10000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (53/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(25/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound2 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(-1631098739/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound3 (t : ℝ) (htI : (⟨(53/64:ℚ), (215/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-36411256741/1250000000000:ℚ), (-115588265953/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(41/256:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(41/256:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(22546104417/40000000000:ℚ), (588252015151/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (5636526104250,5636526104253)) (right:=powerIntervalFromScaled (215/256:ℚ) (5882520151507,5882520151510)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(102546104417/40000000000:ℚ), (2588252015151/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3407478768509/2500000000000:ℚ), (2734559749097/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (102546104417/40000000000:ℚ) (13629915074036,13629915074039)) (right:=powerIntervalFromScaled (2588252015151/1000000000000:ℚ) (13672798745482,13672798745485)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(19089011263/5000000000000:ℚ), (23660103839/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (38178022526,38178022529)) (right:=powerIntervalFromScaled (11/64:ℚ) (47320207675,47320207678)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(19089011263/2500000000000:ℚ), (23660103839/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(321583836631/39062500000:ℚ), (82343746547843/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4001221134267/2000000000000:ℚ), (20007567183537/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (321583836631/39062500000:ℚ) (20006105671335,20006105671338)) (right:=powerIntervalFromScaled (82343746547843/10000000000000:ℚ) (20007567183534,20007567183537)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1361274228951/2000000000000:ℚ), (7004303064123/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (6806371144755,6806371144758)) (right:=powerIntervalFromScaled (215/256:ℚ) (7004303064120,7004303064123)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(150472110589/80000000000:ℚ), (946496786551/500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407478768509/2500000000000:ℚ) (18809013823625,18809013823628)) (right:=powerIntervalFromScaled (2734559749097/2000000000000:ℚ) (18929935731017,18929935731020)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3595559563153/10000000000000:ℚ), (3723907659277/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-11/64:ℚ), (-41/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (11/64 : ℝ)
  have h46 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(55063514387/2000000000000:ℚ), (137658785969/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (275317571935,275317571938)) (right:=powerIntervalFromScaled (11/64:ℚ) (275317571935,275317571938)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-137658785969/5000000000000:ℚ), (-55063514387/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-11/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-137658785969/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (41/256 : ℝ)
  have h58 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(119189923987/5000000000000:ℚ), (238379847977/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (238379847974,238379847977)) (right:=powerIntervalFromScaled (41/256:ℚ) (238379847974,238379847977)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-238379847977/10000000000000:ℚ), (-119189923987/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-41/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-119189923987/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-11/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-41/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-137658785969/5000000000000:ℚ), (-119189923987/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-137658785969/2500000000000:ℚ), (-119189923987/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(10287542154627/2500000000000:ℚ), (20578150704803/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4001221134267/2000000000000:ℚ) (41150168618508,41150168618511)) (right:=powerIntervalFromScaled (20007567183537/10000000000000:ℚ) (41156301409603,41156301409606)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-66905575647/5000000000000:ℚ), (-1448015491/125000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(872973097457/2000000000000:ℚ), (565084367757/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-7406313413/500000000000:ℚ), (-64116967529/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4493099422343/10000000000000:ℚ), (1167200302579/2500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-36411256741/1250000000000:ℚ), (-115588265953/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound3 (t : ℝ) (htI : (⟨(215/256:ℚ), (215/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1255631167/5000000000000:ℚ), (502252469/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5882520151507/10000000000000:ℚ), (588252015151/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (5882520151507,5882520151510)) (right:=powerIntervalFromScaled (215/256:ℚ) (5882520151507,5882520151510)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(25882520151507/10000000000000:ℚ), (2588252015151/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6836399372741/5000000000000:ℚ), (2734559749097/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25882520151507/10000000000000:ℚ) (13672798745482,13672798745485)) (right:=powerIntervalFromScaled (2588252015151/1000000000000:ℚ) (13672798745482,13672798745485)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(19089011263/5000000000000:ℚ), (38178022529/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (38178022526,38178022529)) (right:=powerIntervalFromScaled (41/256:ℚ) (38178022526,38178022529)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(19089011263/2500000000000:ℚ), (38178022529/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(321583836631/39062500000:ℚ), (16465092435509/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4001221134267/2000000000000:ℚ), (20006105671339/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (321583836631/39062500000:ℚ) (20006105671335,20006105671338)) (right:=powerIntervalFromScaled (16465092435509/2000000000000:ℚ) (20006105671336,20006105671339)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(3319646153013/2000000000000:ℚ), (16598230765069/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11073179428027/5000000000000:ℚ), (22146358856059/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2774064045497/5000000000000:ℚ), (-1109625618197/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(297/256:ℚ), (297/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(3330383611997/2000000000000:ℚ), (16651918059989/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(346914959583/625000000000:ℚ), (555063935333/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1255631167/5000000000000:ℚ), (502252469/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip3 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (53/64 : ℝ)≤t) (hhi : t≤(215/256 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (53/64 : ℝ) (215/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound3 (215/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1255631167/5000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (215/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(53/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound3 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(-115588265953/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound4 (t : ℝ) (htI : (⟨(215/256:ℚ), (109/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-105995928417/5000000000000:ℚ), (-7107011143/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(19/128:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(19/128:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5882520151507/10000000000000:ℚ), (306780852777/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (5882520151507,5882520151510)) (right:=powerIntervalFromScaled (109/128:ℚ) (6135617055537,6135617055540)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(25882520151507/10000000000000:ℚ), (1306780852777/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6836399372741/5000000000000:ℚ), (6858318062289/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25882520151507/10000000000000:ℚ) (13672798745482,13672798745485)) (right:=powerIntervalFromScaled (1306780852777/500000000000:ℚ) (13716636124575,13716636124578)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(378793617/125000000000:ℚ), (38178022529/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (30303489360,30303489363)) (right:=powerIntervalFromScaled (41/256:ℚ) (38178022526,38178022529)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(378793617/62500000000:ℚ), (38178022529/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20577428277801/2500000000000:ℚ), (16465092435509/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(80019386549/40000000000:ℚ), (20006105671339/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20577428277801/2500000000000:ℚ) (20004846637250,20004846637253)) (right:=powerIntervalFromScaled (16465092435509/2000000000000:ℚ) (20006105671336,20006105671339)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(175107576603/250000000000:ℚ), (1441025657081/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (7004303064120,7004303064123)) (right:=powerIntervalFromScaled (109/128:ℚ) (7205128285402,7205128285405)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(295780245797/156250000000:ℚ), (9526977612507/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6836399372741/5000000000000:ℚ) (18929935731008,18929935731011)) (right:=powerIntervalFromScaled (6858318062289/5000000000000:ℚ) (19053955225011,19053955225014)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3676036277719/10000000000000:ℚ), (951552132531/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-41/256:ℚ), (-19/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (41/256 : ℝ)
  have h46 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(119189923987/5000000000000:ℚ), (238379847977/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (238379847974,238379847977)) (right:=powerIntervalFromScaled (41/256:ℚ) (238379847974,238379847977)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-238379847977/10000000000000:ℚ), (-119189923987/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-41/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-238379847977/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (19/128 : ℝ)
  have h58 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(40829964613/2000000000000:ℚ), (51037455767/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (204149823065,204149823068)) (right:=powerIntervalFromScaled (19/128:ℚ) (204149823065,204149823068)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-51037455767/2500000000000:ℚ), (-40829964613/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-19/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-40829964613/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-41/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-19/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-238379847977/10000000000000:ℚ), (-40829964613/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-238379847977/5000000000000:ℚ), (-40829964613/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41144885838771/10000000000000:ℚ), (1285942769329/312500000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80019386549/40000000000:ℚ) (41144885838771,41144885838774)) (right:=powerIntervalFromScaled (20006105671339/10000000000000:ℚ) (41150168618525,41150168618528)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-23174675843/2000000000000:ℚ), (-99221864657/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4462560999699/10000000000000:ℚ), (462058490723/1000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-32067378331/2500000000000:ℚ), (-54918309869/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4572397619437/10000000000000:ℚ), (2374427210277/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-105995928417/5000000000000:ℚ), (-7107011143/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound4 (t : ℝ) (htI : (⟨(109/128:ℚ), (109/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(65921777/625000000000:ℚ), (210949689/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6135617055537/10000000000000:ℚ), (306780852777/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (6135617055537,6135617055540)) (right:=powerIntervalFromScaled (109/128:ℚ) (6135617055537,6135617055540)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26135617055537/10000000000000:ℚ), (1306780852777/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6858318062287/5000000000000:ℚ), (6858318062289/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26135617055537/10000000000000:ℚ) (13716636124574,13716636124577)) (right:=powerIntervalFromScaled (1306780852777/500000000000:ℚ) (13716636124575,13716636124578)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(378793617/125000000000:ℚ), (30303489363/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (30303489360,30303489363)) (right:=powerIntervalFromScaled (19/128:ℚ) (30303489360,30303489363)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(378793617/62500000000:ℚ), (30303489363/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20577428277801/2500000000000:ℚ), (82309713111213/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(80019386549/40000000000:ℚ), (10002423318627/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20577428277801/2500000000000:ℚ) (20004846637250,20004846637253)) (right:=powerIntervalFromScaled (82309713111213/10000000000000:ℚ) (20004846637251,20004846637254)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16651447589787/10000000000000:ℚ), (16651447589793/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22144965130503/10000000000000:ℚ), (5536241282627/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5493517540721/10000000000000:ℚ), (-549351754071/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(147/128:ℚ), (147/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(824185843373/500000000000:ℚ), (2060464608433/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5494572289153/10000000000000:ℚ), (1098914457831/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(65921777/625000000000:ℚ), (210949689/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip4 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (215/256 : ℝ)≤t) (hhi : t≤(109/128 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (215/256 : ℝ) (109/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound4 (109/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (65921777/625000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (109/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(215/256 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound4 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(-7107011143/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound5 (t : ℝ) (htI : (⟨(109/128:ℚ), (439/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-107863680721/10000000000000:ℚ), (-3871230369/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(73/512:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(73/512:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6135617055537/10000000000000:ℚ), (1566215324039/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (6135617055537,6135617055540)) (right:=powerIntervalFromScaled (439/512:ℚ) (6264861296153,6264861296156)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26135617055537/10000000000000:ℚ), (6566215324039/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6858318062287/5000000000000:ℚ), (274778238447/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26135617055537/10000000000000:ℚ) (13716636124574,13716636124577)) (right:=powerIntervalFromScaled (6566215324039/2500000000000:ℚ) (13738911922347,13738911922350)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(26811481579/10000000000000:ℚ), (30303489363/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (26811481579,26811481582)) (right:=powerIntervalFromScaled (19/128:ℚ) (30303489360,30303489363)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(26811481579/5000000000000:ℚ), (30303489363/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41151364547821/5000000000000:ℚ), (82309713111213/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20004288259483/10000000000000:ℚ), (10002423318627/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41151364547821/5000000000000:ℚ) (20004288259483,20004288259486)) (right:=powerIntervalFromScaled (82309713111213/10000000000000:ℚ) (20004846637251,20004846637254)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3602564142701/5000000000000:ℚ), (1461325277281/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (7205128285402,7205128285405)) (right:=powerIntervalFromScaled (439/512:ℚ) (7306626386402,7306626386405)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19053955224999/10000000000000:ℚ), (9558566735347/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6858318062287/5000000000000:ℚ) (19053955224999,19053955225002)) (right:=powerIntervalFromScaled (274778238447/200000000000:ℚ) (19117133470691,19117133470694)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(188446879247/500000000000:ℚ), (1917351620733/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-19/128:ℚ), (-73/512:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (19/128 : ℝ)
  have h46 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(40829964613/2000000000000:ℚ), (51037455767/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (204149823065,204149823068)) (right:=powerIntervalFromScaled (19/128:ℚ) (204149823065,204149823068)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-51037455767/2500000000000:ℚ), (-40829964613/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-19/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-51037455767/2500000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (73/512 : ℝ)
  have h58 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73/512:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(18804765163/1000000000000:ℚ), (188047651633/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (188047651630,188047651633)) (right:=powerIntervalFromScaled (73/512:ℚ) (188047651630,188047651633)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-188047651633/10000000000000:ℚ), (-18804765163/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-73/512 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-18804765163/1000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-19/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-73/512 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-51037455767/2500000000000:ℚ), (-18804765163/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-51037455767/1250000000000:ℚ), (-18804765163/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41142543052789/10000000000000:ℚ), (41144885838791/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20004288259483/10000000000000:ℚ) (41142543052789,41142543052792)) (right:=powerIntervalFromScaled (10002423318627/5000000000000:ℚ) (41144885838788,41144885838791)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-99240254939/10000000000000:ℚ), (-91407545699/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4575339470613/10000000000000:ℚ), (4655176347011/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-109856977413/10000000000000:ℚ), (-101186324937/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(93530515911/200000000000:ℚ), (595629165553/1250000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-107863680721/10000000000000:ℚ), (-3871230369/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound5 (t : ℝ) (htI : (⟨(439/512:ℚ), (439/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(681256829/10000000000000:ℚ), (681256843/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6264861296153/10000000000000:ℚ), (1566215324039/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (6264861296153,6264861296156)) (right:=powerIntervalFromScaled (439/512:ℚ) (6264861296153,6264861296156)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26264861296153/10000000000000:ℚ), (6566215324039/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6869455961173/5000000000000:ℚ), (274778238447/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26264861296153/10000000000000:ℚ) (13738911922346,13738911922349)) (right:=powerIntervalFromScaled (6566215324039/2500000000000:ℚ) (13738911922347,13738911922350)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(26811481579/10000000000000:ℚ), (13405740791/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (26811481579,26811481582)) (right:=powerIntervalFromScaled (73/512:ℚ) (26811481579,26811481582)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(26811481579/5000000000000:ℚ), (13405740791/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41151364547821/5000000000000:ℚ), (82302729095651/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20004288259483/10000000000000:ℚ), (20004288259487/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41151364547821/5000000000000:ℚ) (20004288259483,20004288259486)) (right:=powerIntervalFromScaled (82302729095651/10000000000000:ℚ) (20004288259484,20004288259487)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16678489517251/10000000000000:ℚ), (16678489517257/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11072173508741/5000000000000:ℚ), (22144347017487/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1366464375059/2500000000000:ℚ), (-218634300009/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(585/512:ℚ), (585/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16399616271197/10000000000000:ℚ), (8199808135601/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1093307751413/2000000000000:ℚ), (1366634689267/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(681256829/10000000000000:ℚ), (681256843/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip5 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (109/128 : ℝ)≤t) (hhi : t≤(439/512 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (109/128 : ℝ) (439/512 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound5 (439/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (681256829/10000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (439/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(109/128 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound5 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(-3871230369/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound6 (t : ℝ) (htI : (⟨(439/512:ℚ), (221/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-67179506251/10000000000000:ℚ), (21512008327/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(35/256:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(35/256:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6264861296153/10000000000000:ℚ), (6395919918863/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (6264861296153,6264861296156)) (right:=powerIntervalFromScaled (221/256:ℚ) (6395919918860,6395919918863)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26264861296153/10000000000000:ℚ), (26395919918863/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6869455961173/5000000000000:ℚ), (6880712724737/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26264861296153/10000000000000:ℚ) (13738911922346,13738911922349)) (right:=powerIntervalFromScaled (26395919918863/10000000000000:ℚ) (13761425449471,13761425449474)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(11800145561/5000000000000:ℚ), (13405740791/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (23600291122,23600291125)) (right:=powerIntervalFromScaled (73/512:ℚ) (26811481579,26811481582)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(11800145561/2500000000000:ℚ), (13405740791/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(10287038339341/1250000000000:ℚ), (82302729095651/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001887378401/5000000000000:ℚ), (20004288259487/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10287038339341/1250000000000:ℚ) (20003774756802,20003774756805)) (right:=powerIntervalFromScaled (82302729095651/10000000000000:ℚ) (20004288259484,20004288259487)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3653313193201/5000000000000:ℚ), (7408848412801/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (7306626386402,7306626386405)) (right:=powerIntervalFromScaled (221/256:ℚ) (7408848412798,7408848412801)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(477928336767/250000000000:ℚ), (3836218859127/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6869455961173/5000000000000:ℚ) (19117133470680,19117133470683)) (right:=powerIntervalFromScaled (6880712724737/5000000000000:ℚ) (19181094295632,19181094295635)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1904642736693/5000000000000:ℚ), (3875501745157/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-73/512:ℚ), (-35/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (73/512 : ℝ)
  have h46 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73/512:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(18804765163/1000000000000:ℚ), (188047651633/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (188047651630,188047651633)) (right:=powerIntervalFromScaled (73/512:ℚ) (188047651630,188047651633)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-188047651633/10000000000000:ℚ), (-18804765163/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-73/512 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-188047651633/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (35/256 : ℝ)
  have h58 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(86309636107/5000000000000:ℚ), (172619272217/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (172619272214,172619272217)) (right:=powerIntervalFromScaled (35/256:ℚ) (172619272214,172619272217)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-172619272217/10000000000000:ℚ), (-86309636107/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-35/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-86309636107/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-73/512 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-35/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-188047651633/10000000000000:ℚ), (-86309636107/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-188047651633/5000000000000:ℚ), (-86309636107/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(8228077721853/2000000000000:ℚ), (5142817881601/1250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10001887378401/5000000000000:ℚ) (41140388609265,41140388609268)) (right:=powerIntervalFromScaled (20004288259487/10000000000000:ℚ) (41142543052805,41142543052808)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-45708768923/5000000000000:ℚ), (-655568647/78125000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4624320193271/10000000000000:ℚ), (4704704098551/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-20239477209/2000000000000:ℚ), (-92889776749/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(235860498501/500000000000:ℚ), (1201475371149/2500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-67179506251/10000000000000:ℚ), (21512008327/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound6 (t : ℝ) (htI : (⟨(881/1024:ℚ), (881/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1167989/20000000000:ℚ), (583994513/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(143/1024:ℚ), (143/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(143/1024:ℚ), (143/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1266032600757/2000000000000:ℚ), (1582540750947/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (881/1024:ℚ) (6330163003785,6330163003788)) (right:=powerIntervalFromScaled (881/1024:ℚ) (6330163003785,6330163003788)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5266032600757/2000000000000:ℚ), (6582540750947/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13750138987399/10000000000000:ℚ), (13750138987403/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5266032600757/2000000000000:ℚ) (13750138987399,13750138987402)) (right:=powerIntervalFromScaled (6582540750947/2500000000000:ℚ) (13750138987400,13750138987403)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(3146441769/1250000000000:ℚ), (5034306831/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (143/1024:ℚ) (25171534152,25171534155)) (right:=powerIntervalFromScaled (143/1024:ℚ) (25171534152,25171534155)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(3146441769/625000000000:ℚ), (5034306831/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20574862300197/2500000000000:ℚ), (82299449200797/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20004026018229/10000000000000:ℚ), (20004026018233/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20574862300197/2500000000000:ℚ) (20004026018229,20004026018232)) (right:=powerIntervalFromScaled (82299449200797/10000000000000:ℚ) (20004026018230,20004026018233)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8346059362571/5000000000000:ℚ), (4173029681287/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22144056721659/10000000000000:ℚ), (86500221569/39062500000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2725968998261/5000000000000:ℚ), (-5451937996511/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1167/1024:ℚ), (1167/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(8178782986533/5000000000000:ℚ), (1635756597307/1000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2726260995511/5000000000000:ℚ), (340782624439/625000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1167989/20000000000:ℚ), (583994513/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip6 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (439/512 : ℝ)≤t) (hhi : t≤(221/256 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (439/512 : ℝ) (221/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound6 (881/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1167989/20000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (881/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(439/512 : ℝ)) hi
    (L:=(67179506251/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound6 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-67179506251/10000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(21512008327/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((439/512 : ℝ)+(221/256 : ℝ))/2=(881/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound7 (t : ℝ) (htI : (⟨(221/256:ℚ), (445/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-5238854123/2000000000000:ℚ), (62679528649/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(67/512:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(67/512:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(319795995943/500000000000:ℚ), (6528805820341/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (6395919918860,6395919918863)) (right:=powerIntervalFromScaled (445/512:ℚ) (6528805820338,6528805820341)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(1319795995943/500000000000:ℚ), (26528805820341/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13761425449471/10000000000000:ℚ), (3446044103157/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1319795995943/500000000000:ℚ) (13761425449471,13761425449474)) (right:=powerIntervalFromScaled (26528805820341/10000000000000:ℚ) (13784176412625,13784176412628)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(5164481517/2500000000000:ℚ), (188802329/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (20657926068,20657926071)) (right:=powerIntervalFromScaled (35/256:ℚ) (23600291122,23600291125)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(5164481517/1250000000000:ℚ), (188802329/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(4114521099231/500000000000:ℚ), (82296306714737/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000826054621/2500000000000:ℚ), (10001887378403/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4114521099231/500000000000:ℚ) (20003304218484,20003304218487)) (right:=powerIntervalFromScaled (82296306714737/10000000000000:ℚ) (20003774756803,20003774756806)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3704424206399/5000000000000:ℚ), (751179456183/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (7408848412798,7408848412801)) (right:=powerIntervalFromScaled (445/512:ℚ) (7511794561827,7511794561830)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(2397636786953/1250000000000:ℚ), (9622920160847/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13761425449471/10000000000000:ℚ) (19181094295624,19181094295627)) (right:=powerIntervalFromScaled (3446044103157/2500000000000:ℚ) (19245840321691,19245840321694)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3849584268059/10000000000000:ℚ), (3916249222311/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-35/256:ℚ), (-67/512:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (35/256 : ℝ)
  have h46 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(86309636107/5000000000000:ℚ), (172619272217/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (172619272214,172619272217)) (right:=powerIntervalFromScaled (35/256:ℚ) (172619272214,172619272217)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-172619272217/10000000000000:ℚ), (-86309636107/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-35/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-172619272217/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (67/512 : ℝ)
  have h58 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67/512:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(78931777221/5000000000000:ℚ), (31572710889/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (157863554442,157863554445)) (right:=powerIntervalFromScaled (67/512:ℚ) (157863554442,157863554445)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-31572710889/2000000000000:ℚ), (-78931777221/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-67/512 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-78931777221/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-35/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-67/512 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-172619272217/10000000000000:ℚ), (-78931777221/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-172619272217/5000000000000:ℚ), (-78931777221/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(20569207238413/5000000000000:ℚ), (8228077721857/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5000826054621/2500000000000:ℚ) (41138414476826,41138414476829)) (right:=powerIntervalFromScaled (10001887378403/5000000000000:ℚ) (41140388609282,41140388609285)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-10490151019/1250000000000:ℚ), (-76743832413/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1168310329513/2500000000000:ℚ), (4754169905917/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-92899099001/10000000000000:ℚ), (-21238471901/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(594774400707/1250000000000:ℚ), (2423534502459/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-5238854123/2000000000000:ℚ), (62679528649/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound7 (t : ℝ) (htI : (⟨(887/1024:ℚ), (887/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(22781681/400000000000:ℚ), (142385509/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(137/1024:ℚ), (137/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(137/1024:ℚ), (137/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6462133653573/10000000000000:ℚ), (807766706697/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (887/1024:ℚ) (6462133653573,6462133653576)) (right:=powerIntervalFromScaled (887/1024:ℚ) (6462133653573,6462133653576)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26462133653573/10000000000000:ℚ), (3307766706697/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3443192817749/2500000000000:ℚ), (13772771270999/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26462133653573/10000000000000:ℚ) (13772771270996,13772771270999)) (right:=powerIntervalFromScaled (3307766706697/1250000000000:ℚ) (13772771270996,13772771270999)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(11048127061/5000000000000:ℚ), (176770033/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (137/1024:ℚ) (22096254122,22096254125)) (right:=powerIntervalFromScaled (137/1024:ℚ) (22096254122,22096254125)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(11048127061/2500000000000:ℚ), (176770033/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(10286662330091/1250000000000:ℚ), (82293298640737/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20003534236429/10000000000000:ℚ), (20003534236433/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10286662330091/1250000000000:ℚ) (20003534236429,20003534236432)) (right:=powerIntervalFromScaled (82293298640737/10000000000000:ℚ) (20003534236430,20003534236433)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8359796706069/5000000000000:ℚ), (8359796706071/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11071756164521/5000000000000:ℚ), (22143512329047/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5423918916909/10000000000000:ℚ), (-54239189169/100000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1161/1024:ℚ), (1161/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16273465376803/10000000000000:ℚ), (2034183172101/1250000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2712244229467/5000000000000:ℚ), (678061057367/1250000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(22781681/400000000000:ℚ), (142385509/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip7 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (221/256 : ℝ)≤t) (hhi : t≤(445/512 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (221/256 : ℝ) (445/512 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound7 (887/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (22781681/400000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (887/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(221/256 : ℝ)) hi
    (L:=(62679528649/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound7 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-5238854123/2000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(62679528649/10000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((221/256 : ℝ)+(445/512 : ℝ))/2=(887/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound8 (t : ℝ) (htI : (⟨(445/512:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1885712533/1250000000000:ℚ), (26035007771/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3264402910169/5000000000000:ℚ), (666353190077/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (445/512:ℚ) (6528805820338,6528805820341)) (right:=powerIntervalFromScaled (7/8:ℚ) (6663531900767,6663531900770)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(13264402910169/5000000000000:ℚ), (2666353190077/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(110273411301/80000000000:ℚ), (13807164489963/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13264402910169/5000000000000:ℚ) (13784176412625,13784176412628)) (right:=powerIntervalFromScaled (2666353190077/1000000000000:ℚ) (13807164489960,13807164489963)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(359448301/200000000000:ℚ), (20657926071/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (17972415050,17972415053)) (right:=powerIntervalFromScaled (67/512:ℚ) (20657926068,20657926071)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(359448301/100000000000:ℚ), (20657926071/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(10285631370323/1250000000000:ℚ), (82290421984629/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001437368071/5000000000000:ℚ), (20003304218487/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10285631370323/1250000000000:ℚ) (20002874736142,20002874736145)) (right:=powerIntervalFromScaled (82290421984629/10000000000000:ℚ) (20003304218484,20003304218487)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(7511794561827/10000000000000:ℚ), (7615465029451/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (445/512:ℚ) (7511794561827,7511794561830)) (right:=powerIntervalFromScaled (7/8:ℚ) (7615465029448,7615465029451)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19245840321683/10000000000000:ℚ), (603480441263/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (110273411301/80000000000:ℚ) (19245840321683,19245840321686)) (right:=powerIntervalFromScaled (13807164489963/10000000000000:ℚ) (19311374120413,19311374120416)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(194491456563/500000000000:ℚ), (197847038689/500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-67/512:ℚ), (-1/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (67/512 : ℝ)
  have h46 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (67/512:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(78931777221/5000000000000:ℚ), (31572710889/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (157863554442,157863554445)) (right:=powerIntervalFromScaled (67/512:ℚ) (157863554442,157863554445)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-31572710889/2000000000000:ℚ), (-78931777221/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-67/512 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-31572710889/2000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/8 : ℝ)
  have h58 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(143779320409/10000000000000:ℚ), (35944830103/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (143779320409,143779320412)) (right:=powerIntervalFromScaled (1/8:ℚ) (143779320409,143779320412)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-35944830103/2500000000000:ℚ), (-143779320409/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/8 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-143779320409/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-67/512 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-31572710889/2000000000000:ℚ), (-143779320409/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-31572710889/1000000000000:ℚ), (-143779320409/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(20568306317963/5000000000000:ℚ), (20569207238421/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10001437368071/5000000000000:ℚ) (41136612635926,41136612635929)) (right:=powerIntervalFromScaled (20003304218487/10000000000000:ℚ) (41138414476839,41138414476842)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-76750876813/10000000000000:ℚ), (-17475068283/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(590262121523/1250000000000:ℚ), (2401783910869/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-16992337123/2000000000000:ℚ), (-77378204351/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(959895035307/2000000000000:ℚ), (4888529507353/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(1885712533/1250000000000:ℚ), (26035007771/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound8 (t : ℝ) (htI : (⟨(445/512:ℚ), (445/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(652786979/10000000000000:ℚ), (65278699/1000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(67/512:ℚ), (67/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3264402910169/5000000000000:ℚ), (6528805820341/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (445/512:ℚ) (6528805820338,6528805820341)) (right:=powerIntervalFromScaled (445/512:ℚ) (6528805820338,6528805820341)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(13264402910169/5000000000000:ℚ), (26528805820341/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(110273411301/80000000000:ℚ), (3446044103157/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13264402910169/5000000000000:ℚ) (13784176412625,13784176412628)) (right:=powerIntervalFromScaled (26528805820341/10000000000000:ℚ) (13784176412625,13784176412628)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(5164481517/2500000000000:ℚ), (20657926071/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (67/512:ℚ) (20657926068,20657926071)) (right:=powerIntervalFromScaled (67/512:ℚ) (20657926068,20657926071)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(5164481517/1250000000000:ℚ), (20657926071/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(4114521099231/500000000000:ℚ), (82290421984629/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000826054621/2500000000000:ℚ), (20003304218487/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4114521099231/500000000000:ℚ) (20003304218484,20003304218487)) (right:=powerIntervalFromScaled (82290421984629/10000000000000:ℚ) (20003304218484,20003304218487)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1673343879787/1000000000000:ℚ), (8366719398937/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22143257703777/10000000000000:ℚ), (22143257703781/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5409818905911/10000000000000:ℚ), (-5409818905903/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(579/512:ℚ), (579/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1014463442417/625000000000:ℚ), (16231415078677/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(541047169289/1000000000000:ℚ), (5410471692893/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(652786979/10000000000000:ℚ), (65278699/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip8 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (445/512 : ℝ)≤t) (hhi : t≤(7/8 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (445/512 : ℝ) (7/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound8 (445/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (652786979/10000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (445/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(445/512 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound8 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (1885712533/1250000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound9 (t : ℝ) (htI : (⟨(7/8:ℚ), (227/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(33327337911/10000000000000:ℚ), (105985379681/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(29/256:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(29/256:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6663531900767/10000000000000:ℚ), (3469278108293/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6663531900767,6663531900770)) (right:=powerIntervalFromScaled (227/256:ℚ) (6938556216583,6938556216586)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26663531900767/10000000000000:ℚ), (13469278108293/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(345179112249/250000000000:ℚ), (13853850559507/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26663531900767/10000000000000:ℚ) (13807164489960,13807164489963)) (right:=powerIntervalFromScaled (13469278108293/5000000000000:ℚ) (13853850559504,13853850559507)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1332417779/1000000000000:ℚ), (17972415053/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/256:ℚ) (13324177790,13324177793)) (right:=powerIntervalFromScaled (1/8:ℚ) (17972415050,17972415053)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1332417779/500000000000:ℚ), (17972415053/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(321389665969/39062500000:ℚ), (82285050962593/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2500266414861/1250000000000:ℚ), (10001437368073/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (321389665969/39062500000:ℚ) (20002131318888,20002131318891)) (right:=powerIntervalFromScaled (82285050962593/10000000000000:ℚ) (20002874736143,20002874736146)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(951933128681/1250000000000:ℚ), (7824979697999/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (7615465029448,7615465029451)) (right:=powerIntervalFromScaled (227/256:ℚ) (7824979697996,7824979697999)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(4827843530101/2500000000000:ℚ), (19444815072091/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (345179112249/250000000000:ℚ) (19311374120404,19311374120407)) (right:=powerIntervalFromScaled (13853850559507/10000000000000:ℚ) (19444815072088,19444815072091)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(783290044283/2000000000000:ℚ), (4052005646627/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/8:ℚ), (-29/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/8 : ℝ)
  have h46 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(143779320409/10000000000000:ℚ), (35944830103/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (143779320409,143779320412)) (right:=powerIntervalFromScaled (1/8:ℚ) (143779320409,143779320412)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-35944830103/2500000000000:ℚ), (-143779320409/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/8 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-35944830103/2500000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (29/256 : ℝ)
  have h58 : (⟨(29/256:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(58810164043/5000000000000:ℚ), (117620328089/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/256:ℚ) (117620328086,117620328089)) (right:=powerIntervalFromScaled (29/256:ℚ) (117620328086,117620328089)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-117620328089/10000000000000:ℚ), (-58810164043/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-29/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-58810164043/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-29/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-35944830103/2500000000000:ℚ), (-58810164043/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-35944830103/1250000000000:ℚ), (-58810164043/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(10283373453601/2500000000000:ℚ), (20568306317973/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2500266414861/1250000000000:ℚ) (41133493814404,41133493814407)) (right:=powerIntervalFromScaled (10001437368073/5000000000000:ℚ) (41136612635943,41136612635946)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-69908635071/10000000000000:ℚ), (-14296306933/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1188603477697/2500000000000:ℚ), (245948638739/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-77387460851/10000000000000:ℚ), (-31651451697/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2408858407091/5000000000000:ℚ), (4996360235631/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(33327337911/10000000000000:ℚ), (105985379681/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound9 (t : ℝ) (htI : (⟨(7/8:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(200257923/2000000000000:ℚ), (1001289627/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6663531900767/10000000000000:ℚ), (666353190077/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6663531900767,6663531900770)) (right:=powerIntervalFromScaled (7/8:ℚ) (6663531900767,6663531900770)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26663531900767/10000000000000:ℚ), (2666353190077/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(345179112249/250000000000:ℚ), (13807164489963/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26663531900767/10000000000000:ℚ) (13807164489960,13807164489963)) (right:=powerIntervalFromScaled (2666353190077/1000000000000:ℚ) (13807164489960,13807164489963)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(359448301/200000000000:ℚ), (17972415053/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (17972415050,17972415053)) (right:=powerIntervalFromScaled (1/8:ℚ) (17972415050,17972415053)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(359448301/100000000000:ℚ), (17972415053/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(10285631370323/1250000000000:ℚ), (82285050962593/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001437368071/5000000000000:ℚ), (10001437368073/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10285631370323/1250000000000:ℚ) (20002874736142,20002874736145)) (right:=powerIntervalFromScaled (82285050962593/10000000000000:ℚ) (20002874736143,20002874736146)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16761345404231/10000000000000:ℚ), (4190336351059/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11071391137707/5000000000000:ℚ), (22142782275419/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1345359217797/2500000000000:ℚ), (-2690718435589/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/8:ℚ), (9/8:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1614731448241/1000000000000:ℚ), (8073657241207/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5382438160803/10000000000000:ℚ), (1076487632161/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(200257923/2000000000000:ℚ), (1001289627/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip9 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (7/8 : ℝ)≤t) (hhi : t≤(227/256 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (7/8 : ℝ) (227/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound9 (7/8 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (200257923/2000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (7/8 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(7/8 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound9 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (33327337911/10000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound10 (t : ℝ) (htI : (⟨(227/256:ℚ), (115/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(117407233147/10000000000000:ℚ), (296750639073/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(13/128:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/128:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6938556216583/10000000000000:ℚ), (3610548068473/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (227/256:ℚ) (6938556216583,6938556216586)) (right:=powerIntervalFromScaled (115/128:ℚ) (7221096136943,7221096136946)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26938556216583/10000000000000:ℚ), (13610548068473/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13853850559503/10000000000000:ℚ), (868842532989/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26938556216583/10000000000000:ℚ) (13853850559503,13853850559506)) (right:=powerIntervalFromScaled (13610548068473/5000000000000:ℚ) (13901480527821,13901480527824)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9560255151/10000000000000:ℚ), (13324177793/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (9560255151,9560255154)) (right:=powerIntervalFromScaled (29/256:ℚ) (13324177790,13324177793)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9560255151/5000000000000:ℚ), (13324177793/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41134113321393/5000000000000:ℚ), (82275754488073/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000764646731/5000000000000:ℚ), (5000532829723/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41134113321393/5000000000000:ℚ) (20001529293462,20001529293465)) (right:=powerIntervalFromScaled (82275754488073/10000000000000:ℚ) (20002131318889,20002131318892)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1956244924499/2500000000000:ℚ), (4018696980561/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (227/256:ℚ) (7824979697996,7824979697999)) (right:=powerIntervalFromScaled (115/128:ℚ) (8037393961119,8037393961122)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(4861203768019/2500000000000:ℚ), (4895359181793/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13853850559503/10000000000000:ℚ) (19444815072076,19444815072079)) (right:=powerIntervalFromScaled (868842532989/625000000000:ℚ) (19581436727169,19581436727172)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(31968970641/80000000000:ℚ), (82668762149/200000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-29/256:ℚ), (-13/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (29/256 : ℝ)
  have h46 : (⟨(29/256:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(58810164043/5000000000000:ℚ), (117620328089/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/256:ℚ) (117620328086,117620328089)) (right:=powerIntervalFromScaled (29/256:ℚ) (117620328086,117620328089)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-117620328089/10000000000000:ℚ), (-58810164043/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-29/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-117620328089/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (13/128 : ℝ)
  have h58 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(94131743043/10000000000000:ℚ), (47065871523/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (94131743043,94131743046)) (right:=powerIntervalFromScaled (13/128:ℚ) (94131743043,94131743046)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-47065871523/5000000000000:ℚ), (-94131743043/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-13/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-94131743043/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-29/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-13/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-117620328089/10000000000000:ℚ), (-94131743043/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-117620328089/5000000000000:ℚ), (-94131743043/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(41130968255343/10000000000000:ℚ), (5141686726803/1250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10000764646731/5000000000000:ℚ) (41130968255343,41130968255346)) (right:=powerIntervalFromScaled (5000532829723/2500000000000:ℚ) (41133493814421,41133493814424)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-1787283601/312500000000:ℚ), (-45768902329/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(2425565724959/5000000000000:ℚ), (5017828524921/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-63311590421/10000000000000:ℚ), (-101330519/20000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2450898354709/5000000000000:ℚ), (2540570057671/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(117407233147/10000000000000:ℚ), (296750639073/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound10 (t : ℝ) (htI : (⟨(227/256:ℚ), (227/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1216097227/5000000000000:ℚ), (608048617/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(29/256:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(29/256:ℚ), (29/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6938556216583/10000000000000:ℚ), (3469278108293/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (227/256:ℚ) (6938556216583,6938556216586)) (right:=powerIntervalFromScaled (227/256:ℚ) (6938556216583,6938556216586)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26938556216583/10000000000000:ℚ), (13469278108293/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13853850559503/10000000000000:ℚ), (13853850559507/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26938556216583/10000000000000:ℚ) (13853850559503,13853850559506)) (right:=powerIntervalFromScaled (13469278108293/5000000000000:ℚ) (13853850559504,13853850559507)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1332417779/1000000000000:ℚ), (13324177793/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/256:ℚ) (13324177790,13324177793)) (right:=powerIntervalFromScaled (29/256:ℚ) (13324177790,13324177793)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1332417779/500000000000:ℚ), (13324177793/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(321389665969/39062500000:ℚ), (82275754488073/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2500266414861/1250000000000:ℚ), (5000532829723/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (321389665969/39062500000:ℚ) (20002131318888,20002131318891)) (right:=powerIntervalFromScaled (82275754488073/10000000000000:ℚ) (20002131318889,20002131318892)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8409010212607/5000000000000:ℚ), (840901021261/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11070979663691/5000000000000:ℚ), (5535489831847/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2661969451087/5000000000000:ℚ), (-2661969451081/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(285/256:ℚ), (285/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(3195822657977/2000000000000:ℚ), (15979113289889/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1331592774157/2500000000000:ℚ), (532637109663/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1216097227/5000000000000:ℚ), (608048617/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip10 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (227/256 : ℝ)≤t) (hhi : t≤(115/128 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (227/256 : ℝ) (115/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound10 (227/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1216097227/5000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (227/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(227/256 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound10 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (117407233147/10000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound11 (t : ℝ) (htI : (⟨(115/128:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(78572028533/5000000000000:ℚ), (129468211079/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7221096136943/10000000000000:ℚ), (7809136146211/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (7221096136943,7221096136946)) (right:=powerIntervalFromScaled (59/64:ℚ) (7809136146208,7809136146211)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(27221096136943/10000000000000:ℚ), (27809136146211/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(695074026391/500000000000:ℚ), (13999557499863/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27221096136943/10000000000000:ℚ) (13901480527820,13901480527823)) (right:=powerIntervalFromScaled (27809136146211/10000000000000:ℚ) (13999557499860,13999557499863)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(861215203/2000000000000:ℚ), (4780127577/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (4306076015,4306076018)) (right:=powerIntervalFromScaled (13/128:ℚ) (9560255151,9560255154)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(861215203/1000000000000:ℚ), (4780127577/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41128859142257/5000000000000:ℚ), (16453645328559/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000688845229/10000000000000:ℚ), (4000305858693/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41128859142257/5000000000000:ℚ) (20000688845229,20000688845232)) (right:=powerIntervalFromScaled (16453645328559/2000000000000:ℚ) (20001529293462,20001529293465)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(8037393961119/10000000000000:ℚ), (4235463672521/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (8037393961119,8037393961122)) (right:=powerIntervalFromScaled (59/64:ℚ) (8470927345039,8470927345042)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19581436727157/10000000000000:ℚ), (19864296529723/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (695074026391/500000000000:ℚ) (19581436727157,19581436727160)) (right:=powerIntervalFromScaled (13999557499863/10000000000000:ℚ) (19864296529720,19864296529723)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1011537703977/2500000000000:ℚ), (865199777021/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-13/128:ℚ), (-5/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (13/128 : ℝ)
  have h46 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(94131743043/10000000000000:ℚ), (47065871523/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (94131743043,94131743046)) (right:=powerIntervalFromScaled (13/128:ℚ) (94131743043,94131743046)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-47065871523/5000000000000:ℚ), (-94131743043/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-13/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-47065871523/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/64 : ℝ)
  have h58 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(55117773007/10000000000000:ℚ), (5511777301/1000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (55117773007,55117773010)) (right:=powerIntervalFromScaled (5/64:ℚ) (55117773007,55117773010)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-5511777301/1000000000000:ℚ), (-55117773007/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-55117773007/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-13/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-47065871523/5000000000000:ℚ), (-55117773007/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-47065871523/2500000000000:ℚ), (-55117773007/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(20563721310057/5000000000000:ℚ), (41130968255359/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000688845229/10000000000000:ℚ) (41127442620114,41127442620117)) (right:=powerIntervalFromScaled (4000305858693/2000000000000:ℚ) (41130968255356,41130968255359)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-11443909109/2500000000000:ℚ), (-26801106487/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4911865244479/10000000000000:ℚ), (5251589606563/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-25336357011/5000000000000:ℚ), (-14834144429/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4941533533337/10000000000000:ℚ), (1060452464117/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(78572028533/5000000000000:ℚ), (129468211079/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound11 (t : ℝ) (htI : (⟨(115/128:ℚ), (115/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(194097469/400000000000:ℚ), (4852436737/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/128:ℚ), (13/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(7221096136943/10000000000000:ℚ), (3610548068473/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (115/128:ℚ) (7221096136943,7221096136946)) (right:=powerIntervalFromScaled (115/128:ℚ) (7221096136943,7221096136946)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(27221096136943/10000000000000:ℚ), (13610548068473/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(695074026391/500000000000:ℚ), (868842532989/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27221096136943/10000000000000:ℚ) (13901480527820,13901480527823)) (right:=powerIntervalFromScaled (13610548068473/5000000000000:ℚ) (13901480527821,13901480527824)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(9560255151/10000000000000:ℚ), (4780127577/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/128:ℚ) (9560255151,9560255154)) (right:=powerIntervalFromScaled (13/128:ℚ) (9560255151,9560255154)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(9560255151/5000000000000:ℚ), (4780127577/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41134113321393/5000000000000:ℚ), (16453645328559/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000764646731/5000000000000:ℚ), (4000305858693/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41134113321393/5000000000000:ℚ) (20001529293462,20001529293465)) (right:=powerIntervalFromScaled (16453645328559/2000000000000:ℚ) (20001529293462,20001529293465)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1054740081347/625000000000:ℚ), (8437920650779/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(5535323224319/2500000000000:ℚ), (4324471269/1953125000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-329090724733/625000000000:ℚ), (-2632725797859/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(141/128:ℚ), (141/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(15810912097359/10000000000000:ℚ), (3952728024341/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5270304032453/10000000000000:ℚ), (1054060806491/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(194097469/400000000000:ℚ), (4852436737/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip11 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (115/128 : ℝ)≤t) (hhi : t≤(59/64 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (115/128 : ℝ) (59/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound11 (115/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (194097469/400000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (115/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(115/128 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound11 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (78572028533/5000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound12 (t : ℝ) (htI : (⟨(59/64:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(122035244769/5000000000000:ℚ), (243321084113/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(244035504569/312500000000:ℚ), (9079953306263/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (7809136146208,7809136146211)) (right:=powerIntervalFromScaled (31/32:ℚ) (9079953306260,9079953306263)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(869035504569/312500000000:ℚ), (29079953306263/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(699977874993/500000000000:ℚ), (14206854388191/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (869035504569/312500000000:ℚ) (13999557499860,13999557499863)) (right:=powerIntervalFromScaled (29079953306263/10000000000000:ℚ) (14206854388188,14206854388191)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(265670947/10000000000000:ℚ), (2153038009/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (265670947,265670950)) (right:=powerIntervalFromScaled (5/64:ℚ) (4306076015,4306076018)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(265670947/5000000000000:ℚ), (2153038009/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41124818737189/5000000000000:ℚ), (82257718284523/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(500001062523/250000000000:ℚ), (20000688845233/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41124818737189/5000000000000:ℚ) (20000042500920,20000042500923)) (right:=powerIntervalFromScaled (82257718284523/10000000000000:ℚ) (20000688845230,20000688845233)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(8470927345039/10000000000000:ℚ), (9372855025819/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (8470927345039,8470927345042)) (right:=powerIntervalFromScaled (31/32:ℚ) (9372855025816,9372855025819)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(1241518533107/625000000000:ℚ), (20468959920113/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (699977874993/500000000000:ℚ) (19864296529712,19864296529715)) (right:=powerIntervalFromScaled (14206854388191/10000000000000:ℚ) (20468959920110,20468959920113)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(2069212939519/5000000000000:ℚ), (117961074179/250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/64:ℚ), (-1/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/64 : ℝ)
  have h46 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(55117773007/10000000000000:ℚ), (5511777301/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (55117773007,55117773010)) (right:=powerIntervalFromScaled (5/64:ℚ) (55117773007,55117773010)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-5511777301/1000000000000:ℚ), (-55117773007/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-5511777301/1000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/32 : ℝ)
  have h58 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(8501470343/10000000000000:ℚ), (4250735173/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (8501470343,8501470346)) (right:=powerIntervalFromScaled (1/32:ℚ) (8501470343,8501470346)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-4250735173/5000000000000:ℚ), (-8501470343/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-8501470343/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-5511777301/1000000000000:ℚ), (-8501470343/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-5511777301/500000000000:ℚ), (-8501470343/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(8224946269047/2000000000000:ℚ), (20563721310067/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (500001062523/250000000000:ℚ) (41124731345235,41124731345238)) (right:=powerIntervalFromScaled (20000688845233/10000000000000:ℚ) (41127442620131,41127442620134)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-13402585551/5000000000000:ℚ), (-413420811/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1255970870029/2500000000000:ℚ), (2864000512207/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-29672788307/10000000000000:ℚ), (-4576485693/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(5028459965809/10000000000000:ℚ), (5757673812721/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(122035244769/5000000000000:ℚ), (243321084113/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound12 (t : ℝ) (htI : (⟨(59/64:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(198596699/156250000000:ℚ), (3177547187/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(244035504569/312500000000:ℚ), (7809136146211/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (7809136146208,7809136146211)) (right:=powerIntervalFromScaled (59/64:ℚ) (7809136146208,7809136146211)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(869035504569/312500000000:ℚ), (27809136146211/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(699977874993/500000000000:ℚ), (13999557499863/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (869035504569/312500000000:ℚ) (13999557499860,13999557499863)) (right:=powerIntervalFromScaled (27809136146211/10000000000000:ℚ) (13999557499860,13999557499863)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(861215203/2000000000000:ℚ), (2153038009/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (4306076015,4306076018)) (right:=powerIntervalFromScaled (5/64:ℚ) (4306076015,4306076018)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(861215203/1000000000000:ℚ), (2153038009/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41128859142257/5000000000000:ℚ), (82257718284523/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000688845229/10000000000000:ℚ), (20000688845233/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41128859142257/5000000000000:ℚ) (20000688845229,20000688845232)) (right:=powerIntervalFromScaled (82257718284523/10000000000000:ℚ) (20000688845230,20000688845233)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1699490282253/1000000000000:ℚ), (8497451411267/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22140362537891/10000000000000:ℚ), (22140362537897/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5145459715367/10000000000000:ℚ), (-5145459715357/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(69/64:ℚ), (69/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(15474509712309/10000000000000:ℚ), (15474509712313/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5158169904103/10000000000000:ℚ), (1031633980821/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(198596699/156250000000:ℚ), (3177547187/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip12 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (59/64 : ℝ)≤t) (hhi : t≤(31/32 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (59/64 : ℝ) (31/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound12 (59/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (198596699/156250000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (59/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(59/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound12 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (122035244769/5000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound13 (t : ℝ) (htI : (⟨(31/32:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(40726972713/1000000000000:ℚ), (965843988627/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(0:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(453997665313/500000000000:ℚ), (2404750199189/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9079953306260,9079953306263)) (right:=powerIntervalFromScaled (17/16:ℚ) (12023750995942,12023750995945)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(1453997665313/500000000000:ℚ), (6404750199189/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14206854388187/10000000000000:ℚ), (2932943830151/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1453997665313/500000000000:ℚ) (14206854388187,14206854388190)) (right:=powerIntervalFromScaled (6404750199189/2000000000000:ℚ) (14664719150752,14664719150755)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(0:ℚ), (546279951/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1/16:ℚ) (2185119801,2185119804)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(0:ℚ), (546279951/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20562276533121/2500000000000:ℚ), (16450695274419/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(9999999999999/5000000000000:ℚ), (20000349560807/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20562276533121/2500000000000:ℚ) (19999999999998,20000000000001)) (right:=powerIntervalFromScaled (16450695274419/2000000000000:ℚ) (20000349560804,20000349560807)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1171606878227/1250000000000:ℚ), (2263294305119/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9372855025816,9372855025819)) (right:=powerIntervalFromScaled (17/16:ℚ) (11316471525592,11316471525595)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(10234479960049/5000000000000:ℚ), (5459318836377/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14206854388187/10000000000000:ℚ) (20468959920098,20468959920101)) (right:=powerIntervalFromScaled (2932943830151/2000000000000:ℚ) (21837275345505,21837275345508)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4292135752981/10000000000000:ℚ), (345537571577/625000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/32:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/32 : ℝ)
  have h46 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(8501470343/10000000000000:ℚ), (4250735173/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (8501470343,8501470346)) (right:=powerIntervalFromScaled (1/32:ℚ) (8501470343,8501470346)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-4250735173/5000000000000:ℚ), (-8501470343/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-4250735173/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/16 : ℝ)
  have h58 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(1092559901/312500000000:ℚ), (6992383367/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (34961916832,34961916835)) (right:=powerIntervalFromScaled (1/16:ℚ) (34961916832,34961916835)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h60SignedHi : signedNormPower p (1/16 : ℝ)=v60 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v60,v36,v58,v2,v50]
  have h60Hi : v60≤(6992383367/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h60.2
  have h44Lo : (-1/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v68 : ℝ := signedNormPower p v44
  have h68 : (⟨(-4250735173/5000000000000:ℚ), (6992383367/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h60SignedHi.trans_le h60Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v70 : ℝ := v4 * v68
  have h70 : (⟨(-4250735173/2500000000000:ℚ), (6992383367/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v28 ^ v36
  have h72 : (⟨(41124553066233/10000000000000:ℚ), (4112601938383/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9999999999999/5000000000000:ℚ) (41124553066233,41124553066236)) (right:=powerIntervalFromScaled (20000349560807/10000000000000:ℚ) (41126019383827,41126019383830)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-4134498597/10000000000000:ℚ), (17002940691/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v34 * v42
  have h76 : (⟨(162827534959/312500000000:ℚ), (3355750323133/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v0 * v74
  have h78 : (⟨(-4576807257/10000000000000:ℚ), (18821915287/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h74) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(5191659203401/10000000000000:ℚ), (6716077453523/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v30 / v6
  have h82 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v80 - v82
  have h84 : (⟨(40726972713/1000000000000:ℚ), (965843988627/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h80 h82) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v68,v70,v72,v74,v76,v78,v80,v82,v84,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h84

private theorem cyclicDeficitBound13 (t : ℝ) (htI : (⟨(31/32:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(20403776407/5000000000000:ℚ), (20403776413/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(453997665313/500000000000:ℚ), (9079953306263/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9079953306260,9079953306263)) (right:=powerIntervalFromScaled (31/32:ℚ) (9079953306260,9079953306263)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(1453997665313/500000000000:ℚ), (29079953306263/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14206854388187/10000000000000:ℚ), (14206854388191/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1453997665313/500000000000:ℚ) (14206854388187,14206854388190)) (right:=powerIntervalFromScaled (29079953306263/10000000000000:ℚ) (14206854388188,14206854388191)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(265670947/10000000000000:ℚ), (5313419/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (265670947,265670950)) (right:=powerIntervalFromScaled (1/32:ℚ) (265670947,265670950)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(265670947/5000000000000:ℚ), (5313419/100000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41124818737189/5000000000000:ℚ), (82249637474387/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(500001062523/250000000000:ℚ), (20000042500923/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41124818737189/5000000000000:ℚ) (20000042500920,20000042500923)) (right:=powerIntervalFromScaled (82249637474387/10000000000000:ℚ) (20000042500920,20000042500923)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(17246552953083/10000000000000:ℚ), (17246552953089/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(5534911761917/2500000000000:ℚ), (2767455880959/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-4893094094589/10000000000000:ℚ), (-4893094094579/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(33/32:ℚ), (33/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(14801704942209/10000000000000:ℚ), (14801704942213/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(4933901647403/10000000000000:ℚ), (986780329481/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(20403776407/5000000000000:ℚ), (20403776413/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip13 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (31/32 : ℝ)≤t) (hhi : t≤(17/16 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (31/32 : ℝ) (17/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound13 (31/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (20403776407/5000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (31/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(31/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound13 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (40726972713/1000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound14 (t : ℝ) (htI : (⟨(17/16:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(342938270713/10000000000000:ℚ), (158433342373/400000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6011875497971/5000000000000:ℚ), (19706361235751/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (12023750995942,12023750995945)) (right:=powerIntervalFromScaled (5/4:ℚ) (19706361235748,19706361235751)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(16011875497971/5000000000000:ℚ), (39706361235751/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14664719150751/10000000000000:ℚ), (1573959127539/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16011875497971/5000000000000:ℚ) (14664719150751,14664719150754)) (right:=powerIntervalFromScaled (39706361235751/10000000000000:ℚ) (15739591275387,15739591275390)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2185119801/10000000000000:ℚ), (73910753651/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (2185119801,2185119804)) (right:=powerIntervalFromScaled (1/4:ℚ) (147821507299,147821507302)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2185119801/5000000000000:ℚ), (73910753651/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41126738186043/5000000000000:ℚ), (82544749147091/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000087390201/2500000000000:ℚ), (20023619451093/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41126738186043/5000000000000:ℚ) (20000349560804,20000349560807)) (right:=powerIntervalFromScaled (82544749147091/10000000000000:ℚ) (20023619451090,20023619451093)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1414558940699/1250000000000:ℚ), (15765088988601/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (11316471525592,11316471525595)) (right:=powerIntervalFromScaled (5/4:ℚ) (15765088988598,15765088988601)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(21837275345493/10000000000000:ℚ), (25227059928711/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14664719150751/10000000000000:ℚ) (21837275345493,21837275345496)) (right:=powerIntervalFromScaled (1573959127539/1000000000000:ℚ) (25227059928708,25227059928711)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4485846371939/10000000000000:ℚ), (902418498827/1250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/16:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/16 : ℝ)
  have h46 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1092559901/312500000000:ℚ), (6992383367/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (34961916832,34961916835)) (right:=powerIntervalFromScaled (1/16:ℚ) (34961916832,34961916835)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (1092559901/312500000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (1/4 : ℝ)
  have h56 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(295643014601/5000000000000:ℚ), (118257205841/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (591286029202,591286029205)) (right:=powerIntervalFromScaled (1/4:ℚ) (591286029202,591286029205)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (1/4 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(118257205841/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/4 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(1092559901/312500000000:ℚ), (118257205841/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(1092559901/156250000000:ℚ), (118257205841/1000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(8225203876763/2000000000000:ℚ), (20611845263223/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5000087390201/2500000000000:ℚ) (41126019383815,41126019383818)) (right:=powerIntervalFromScaled (20023619451093/10000000000000:ℚ) (41223690526443,41223690526446)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(16962050891/10000000000000:ℚ), (71887097033/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(5445638061679/10000000000000:ℚ), (8763999686689/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(3755330219/2000000000000:ℚ), (63662062939/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(640915968373/1250000000000:ℚ), (4372611517797/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(342938270713/10000000000000:ℚ), (158433342373/400000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound14 (t : ℝ) (htI : (⟨(17/16:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(9235039839/625000000000:ℚ), (147760637437/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6011875497971/5000000000000:ℚ), (2404750199189/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (12023750995942,12023750995945)) (right:=powerIntervalFromScaled (17/16:ℚ) (12023750995942,12023750995945)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(16011875497971/5000000000000:ℚ), (6404750199189/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(14664719150751/10000000000000:ℚ), (2932943830151/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16011875497971/5000000000000:ℚ) (14664719150751,14664719150754)) (right:=powerIntervalFromScaled (6404750199189/2000000000000:ℚ) (14664719150752,14664719150755)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2185119801/10000000000000:ℚ), (546279951/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (2185119801,2185119804)) (right:=powerIntervalFromScaled (1/16:ℚ) (2185119801,2185119804)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2185119801/5000000000000:ℚ), (546279951/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41126738186043/5000000000000:ℚ), (16450695274419/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(5000087390201/2500000000000:ℚ), (20000349560807/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41126738186043/5000000000000:ℚ) (20000349560804,20000349560807)) (right:=powerIntervalFromScaled (16450695274419/2000000000000:ℚ) (20000349560804,20000349560807)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(3560476492049/2000000000000:ℚ), (17802382460251/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11069993478409/5000000000000:ℚ), (22139986956823/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-2168802248289/5000000000000:ℚ), (-4337604496567/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(15/16:ℚ), (15/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1682011925251/1250000000000:ℚ), (3364023850503/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2242682567001/5000000000000:ℚ), (1121341283501/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(9235039839/625000000000:ℚ), (147760637437/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip14 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (17/16 : ℝ)≤t) (hhi : t≤(5/4 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (17/16 : ℝ) (5/4 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound14 (17/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (9235039839/625000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (17/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(17/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound14 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (342938270713/10000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound15 (t : ℝ) (htI : (⟨(5/4:ℚ), (23/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(708118339831/10000000000000:ℚ), (19494737681/39062500000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/16:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(4926590308937/2500000000000:ℚ), (30138933081313/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (19706361235748,19706361235751)) (right:=powerIntervalFromScaled (23/16:ℚ) (30138933081310,30138933081313)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(9926590308937/2500000000000:ℚ), (50138933081313/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7869795637693/5000000000000:ℚ), (2124372964129/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9926590308937/2500000000000:ℚ) (15739591275386,15739591275389)) (right:=powerIntervalFromScaled (50138933081313/10000000000000:ℚ) (16994983713029,16994983713032)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(147821507299/10000000000000:ℚ), (810164658817/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (147821507299,147821507302)) (right:=powerIntervalFromScaled (7/16:ℚ) (810164658814,810164658817)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(147821507299/5000000000000:ℚ), (810164658817/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41272374573541/5000000000000:ℚ), (83869435450121/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20023619451089/10000000000000:ℚ), (20128759599087/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41272374573541/5000000000000:ℚ) (20023619451089,20023619451092)) (right:=powerIntervalFromScaled (83869435450121/10000000000000:ℚ) (20128759599084,20128759599087)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(7882544494299/5000000000000:ℚ), (4193242863487/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (15765088988598,15765088988601)) (right:=powerIntervalFromScaled (23/16:ℚ) (20966214317432,20966214317435)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(5045411985739/2000000000000:ℚ), (460971803577/156250000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7869795637693/5000000000000:ℚ) (25227059928695,25227059928698)) (right:=powerIntervalFromScaled (2124372964129/1250000000000:ℚ) (29502195428925,29502195428928)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(534370027701/1000000000000:ℚ), (8311001906959/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/4:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/4 : ℝ)
  have h46 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(295643014601/5000000000000:ℚ), (118257205841/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (591286029202,591286029205)) (right:=powerIntervalFromScaled (1/4:ℚ) (591286029202,591286029205)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/4 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (295643014601/5000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (7/16 : ℝ)
  have h56 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(1851804934433/10000000000000:ℚ), (462951233609/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (1851804934433,1851804934436)) (right:=powerIntervalFromScaled (7/16:ℚ) (1851804934433,1851804934436)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (7/16 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(462951233609/2500000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/4 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(7/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(295643014601/5000000000000:ℚ), (462951233609/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(295643014601/2500000000000:ℚ), (462951233609/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(20611845263213/5000000000000:ℚ), (20833234913777/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20023619451089/10000000000000:ℚ) (41223690526426,41223690526429)) (right:=powerIntervalFromScaled (20128759599087/10000000000000:ℚ) (41666469827551,41666469827554)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(56763726963/2000000000000:ℚ), (44920891623/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(6487038388279/10000000000000:ℚ), (2522305968743/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(314181552367/10000000000000:ℚ), (994530572177/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(2746253908051/5000000000000:ℚ), (1955008464521/2000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(708118339831/10000000000000:ℚ), (19494737681/39062500000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound15 (t : ℝ) (htI : (⟨(5/4:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(264890035949/5000000000000:ℚ), (52978007191/1000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(4926590308937/2500000000000:ℚ), (19706361235751/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (19706361235748,19706361235751)) (right:=powerIntervalFromScaled (5/4:ℚ) (19706361235748,19706361235751)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(9926590308937/2500000000000:ℚ), (39706361235751/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(7869795637693/5000000000000:ℚ), (1573959127539/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9926590308937/2500000000000:ℚ) (15739591275386,15739591275389)) (right:=powerIntervalFromScaled (39706361235751/10000000000000:ℚ) (15739591275387,15739591275390)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(147821507299/10000000000000:ℚ), (73910753651/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (147821507299,147821507302)) (right:=powerIntervalFromScaled (1/4:ℚ) (147821507299,147821507302)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(147821507299/5000000000000:ℚ), (73910753651/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(41272374573541/5000000000000:ℚ), (82544749147091/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20023619451089/10000000000000:ℚ), (20023619451093/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41272374573541/5000000000000:ℚ) (20023619451089,20023619451092)) (right:=powerIntervalFromScaled (82544749147091/10000000000000:ℚ) (20023619451090,20023619451093)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(19107234224667/10000000000000:ℚ), (19107234224673/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11082873129983/5000000000000:ℚ), (22165746259971/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-382314004413/1250000000000:ℚ), (-3058512035293/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(5382438160803/5000000000000:ℚ), (10764876321609/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1794146053601/5000000000000:ℚ), (3588292107203/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(264890035949/5000000000000:ℚ), (52978007191/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip15 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (5/4 : ℝ)≤t) (hhi : t≤(23/16 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (5/4 : ℝ) (23/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound15 (5/4 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (264890035949/5000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (5/4 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(5/4 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound15 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (708118339831/10000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound16 (t : ℝ) (htI : (⟨(23/16:ℚ), (13/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(521583552809/10000000000000:ℚ), (66682600757/125000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/8:ℚ), (-7/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3013893308131/1000000000000:ℚ), (10937907321909/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (30138933081310,30138933081313)) (right:=powerIntervalFromScaled (13/8:ℚ) (43751629287633,43751629287636)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5013893308131/1000000000000:ℚ), (15937907321909/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(4248745928257/2500000000000:ℚ), (9196134120379/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5013893308131/1000000000000:ℚ) (16994983713028,16994983713031)) (right:=powerIntervalFromScaled (15937907321909/2500000000000:ℚ) (18392268240755,18392268240758)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(405082329407/5000000000000:ℚ), (598984054733/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (810164658814,810164658817)) (right:=powerIntervalFromScaled (5/8:ℚ) (2395936218929,2395936218932)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(405082329407/2500000000000:ℚ), (598984054733/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(327614982227/39062500000:ℚ), (87040978570351/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20128759599083/10000000000000:ℚ), (20376034136397/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (327614982227/39062500000:ℚ) (20128759599083,20128759599086)) (right:=powerIntervalFromScaled (87040978570351/10000000000000:ℚ) (20376034136394,20376034136397)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(2620776789679/1250000000000:ℚ), (26924079561623/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (20966214317432,20966214317435)) (right:=powerIntervalFromScaled (13/8:ℚ) (26924079561620,26924079561623)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(2950219542891/1000000000000:ℚ), (8665547453573/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4248745928257/2500000000000:ℚ) (29502195428910,29502195428913)) (right:=powerIntervalFromScaled (9196134120379/5000000000000:ℚ) (34662189814289,34662189814292)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(6048727570231/10000000000000:ℚ), (9126127452617/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/16 : ℝ)
  have h46 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1851804934433/10000000000000:ℚ), (462951233609/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (1851804934433,1851804934436)) (right:=powerIntervalFromScaled (7/16:ℚ) (1851804934433,1851804934436)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (7/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (1851804934433/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (5/8 : ℝ)
  have h56 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(239593621893/625000000000:ℚ), (3833497950291/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (3833497950288,3833497950291)) (right:=powerIntervalFromScaled (5/8:ℚ) (3833497950288,3833497950291)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (5/8 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(3833497950291/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (7/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(5/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(1851804934433/10000000000000:ℚ), (3833497950291/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(1851804934433/5000000000000:ℚ), (3833497950291/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(20833234913767/5000000000000:ℚ), (341738644479/80000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20128759599083/10000000000000:ℚ) (41666469827534,41666469827537)) (right:=powerIntervalFromScaled (20376034136397/10000000000000:ℚ) (42717330559872,42717330559875)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(867004052061/10000000000000:ℚ), (1840087708971/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(7342913321157/10000000000000:ℚ), (11078753682379/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(19195122911/200000000000:ℚ), (2036940292077/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(132649325727/250000000000:ℚ), (10118997536829/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(521583552809/10000000000000:ℚ), (66682600757/125000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound16 (t : ℝ) (htI : (⟨(23/16:ℚ), (23/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(104031520767/1000000000000:ℚ), (260078801921/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/16:ℚ), (-7/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3013893308131/1000000000000:ℚ), (30138933081313/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (30138933081310,30138933081313)) (right:=powerIntervalFromScaled (23/16:ℚ) (30138933081310,30138933081313)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5013893308131/1000000000000:ℚ), (50138933081313/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(4248745928257/2500000000000:ℚ), (2124372964129/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5013893308131/1000000000000:ℚ) (16994983713028,16994983713031)) (right:=powerIntervalFromScaled (50138933081313/10000000000000:ℚ) (16994983713029,16994983713032)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(405082329407/5000000000000:ℚ), (810164658817/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (810164658814,810164658817)) (right:=powerIntervalFromScaled (7/16:ℚ) (810164658814,810164658817)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(405082329407/2500000000000:ℚ), (810164658817/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(327614982227/39062500000:ℚ), (83869435450121/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20128759599083/10000000000000:ℚ), (20128759599087/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (327614982227/39062500000:ℚ) (20128759599083,20128759599086)) (right:=powerIntervalFromScaled (83869435450121/10000000000000:ℚ) (20128759599084,20128759599087)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(20631230428267/10000000000000:ℚ), (20631230428273/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(348158348453/156250000000:ℚ), (11141067150499/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1650903872731/10000000000000:ℚ), (-1650903872719/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/16:ℚ), (9/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1614731448241/2000000000000:ℚ), (8073657241207/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2691219080401/10000000000000:ℚ), (2691219080403/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(104031520767/1000000000000:ℚ), (260078801921/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip16 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (23/16 : ℝ)≤t) (hhi : t≤(13/8 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (23/16 : ℝ) (13/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound16 (23/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (104031520767/1000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (23/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(23/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound16 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (521583552809/10000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound17 (t : ℝ) (htI : (⟨(13/8:ℚ), (2:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-3099515854147/10000000000000:ℚ), (1567034767713/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1:ℚ), (-5/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/8:ℚ), (1:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(43751629287633/10000000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (43751629287633,43751629287636)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(63751629287633/10000000000000:ℚ), (102249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(3678453648151/2000000000000:ℚ), (10742239887089/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63751629287633/10000000000000:ℚ) (18392268240755,18392268240758)) (right:=powerIntervalFromScaled (102249106132487/10000000000000:ℚ) (21484479774175,21484479774178)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2395936218929/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (2395936218929,2395936218932)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2395936218929/5000000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(43520489285171/5000000000000:ℚ), (102249106132491/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20376034136393/10000000000000:ℚ), (10742239887089/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43520489285171/5000000000000:ℚ) (20376034136393,20376034136396)) (right:=powerIntervalFromScaled (102249106132491/10000000000000:ℚ) (21484479774175,21484479774178)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(51/25:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1346203978081/500000000000:ℚ), (10281138266561/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (26924079561620,26924079561623)) (right:=powerIntervalFromScaled (2:ℚ) (41124553066241,41124553066244)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(34662189814277/10000000000000:ℚ), (4759207912281/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3678453648151/2000000000000:ℚ) (34662189814277,34662189814280)) (right:=powerIntervalFromScaled (10742239887089/5000000000000:ℚ) (47592079122807,47592079122810)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(5657260631993/10000000000000:ℚ), (11864384012261/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(5/8:ℚ), (1:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/8 : ℝ)
  have h46 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(239593621893/625000000000:ℚ), (3833497950291/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (3833497950288,3833497950291)) (right:=powerIntervalFromScaled (5/8:ℚ) (3833497950288,3833497950291)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (5/8 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (239593621893/625000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := v2 ^ v36
  have h56 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h2 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56SignedHi : signedNormPower p (1 : ℝ)=v56 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v56,v36,v2,v50]
  have h56Hi : v56≤(5000000000001/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.2
  have h44Lo : (5/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v64 : ℝ := signedNormPower p v44
  have h64 : (⟨(239593621893/625000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h56SignedHi.trans_le h56Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v66 : ℝ := v4 * v64
  have h66 : (⟨(239593621893/312500000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v28 ^ v36
  have h68 : (⟨(8543466111971/2000000000000:ℚ), (4759207912281/1000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20376034136393/10000000000000:ℚ) (42717330559855,42717330559858)) (right:=powerIntervalFromScaled (10742239887089/5000000000000:ℚ) (47592079122807,47592079122810)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v66 / v68
  have h70 : (⟨(1610981499839/10000000000000:ℚ), (9363881/20000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h68 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v42
  have h72 : (⟨(3433844058407/5000000000000:ℚ), (576115504621/400000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v0 * v70
  have h74 : (⟨(1783324300691/10000000000000:ℚ), (518281449469/1000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h70) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 - v74
  have h76 : (⟨(421218405531/2500000000000:ℚ), (6309781657417/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h72 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v30 / v6
  have h78 : (⟨(4784389476269/10000000000000:ℚ), (4784389476271/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(-3099515854147/10000000000000:ℚ), (1567034767713/2000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v64,v66,v68,v70,v72,v74,v76,v78,v80,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h80

private theorem cyclicDeficitBound17 (t : ℝ) (htI : (⟨(29/16:ℚ), (29/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(2008644459463/10000000000000:ℚ), (80345778379/400000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) t) := by
  let p : ℝ := (76/25 : ℝ)
  have hpI : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(76/25 : ℝ) := by norm_num
  let v0 : ℝ := (55349/50000 : ℝ)
  have h0 : (⟨(55349/50000:ℚ), (55349/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55349/50000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-13/16:ℚ), (-13/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/16:ℚ), (13/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6097687540289/1000000000000:ℚ), (60976875402893/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/16:ℚ) (60976875402890,60976875402893)) (right:=powerIntervalFromScaled (29/16:ℚ) (60976875402890,60976875402893)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(8097687540289/1000000000000:ℚ), (80976875402893/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(19897703975591/10000000000000:ℚ), (9948851987797/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8097687540289/1000000000000:ℚ) (19897703975591,19897703975594)) (right:=powerIntervalFromScaled (80976875402893/10000000000000:ℚ) (19897703975591,19897703975594)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2659702417747/5000000000000:ℚ), (5319404835497/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/16:ℚ) (5319404835494,5319404835497)) (right:=powerIntervalFromScaled (13/16:ℚ) (5319404835494,5319404835497)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2659702417747/2500000000000:ℚ), (5319404835497/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(5805494737717/625000000000:ℚ), (92887915803481/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20816496490939/10000000000000:ℚ), (20816496490943/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5805494737717/625000000000:ℚ) (20816496490939,20816496490942)) (right:=powerIntervalFromScaled (92887915803481/10000000000000:ℚ) (20816496490940,20816496490943)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(55349/25000:ℚ), (55349/25000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(30349/25000:ℚ), (30349/25000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(188711068111/78125000000:ℚ), (24155016718213/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(23043445285539/10000000000000:ℚ), (4608689057109/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(1111571432663/10000000000000:ℚ), (555785716337/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/16:ℚ), (3/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(2691219080401/10000000000000:ℚ), (2691219080403/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2242682567/25000000000:ℚ), (897073026801/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(2008644459463/10000000000000:ℚ), (80345778379/400000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip17 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (13/8 : ℝ)≤t) (hhi : t≤(2 : ℝ)) : cyclicRatio (76/25 : ℝ) t≤(55349/50000 : ℝ) := by
  have hp : 1<(76/25 : ℝ) := by norm_num
  have hi : t∈Set.Icc (13/8 : ℝ) (2 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound17 (29/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (2008644459463/10000000000000 : ℝ)≤cyclicLineDeficit (76/25 : ℝ) (55349/50000 : ℝ) (29/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(13/8 : ℝ)) hi
    (L:=(1567034767713/2000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound17 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-3099515854147/10000000000000 : ℝ)≤cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (76/25 : ℝ) (55349/50000 : ℝ) u≤(1567034767713/2000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((13/8 : ℝ)+(2 : ℝ))/2=(29/16 : ℝ) by norm_num]
    linarith only [value]

private theorem capAt300CellNoncyclic303d100To76d25 : cyclicConstant (76/25 : ℝ)≤(55349/50000 : ℝ) := by
  refine HlawkaSchatten.DiagonalCutoff4.cyclicConstant_upper_of_ratios
    (p:=(76/25 : ℝ)) (K:=(55349/50000 : ℝ)) (by norm_num) ?_
  intro t ht
  by_cases h0 : t≤(11/16 : ℝ)
  · exact cyclicDerivativeStrip0 t ht (by linarith only [ht.1]) h0
  by_cases h1 : t≤(25/32 : ℝ)
  · exact cyclicDerivativeStrip1 t ht (by linarith only [h0]) h1
  by_cases h2 : t≤(53/64 : ℝ)
  · exact cyclicDerivativeStrip2 t ht (by linarith only [h1]) h2
  by_cases h3 : t≤(215/256 : ℝ)
  · exact cyclicDerivativeStrip3 t ht (by linarith only [h2]) h3
  by_cases h4 : t≤(109/128 : ℝ)
  · exact cyclicDerivativeStrip4 t ht (by linarith only [h3]) h4
  by_cases h5 : t≤(439/512 : ℝ)
  · exact cyclicDerivativeStrip5 t ht (by linarith only [h4]) h5
  by_cases h6 : t≤(221/256 : ℝ)
  · exact cyclicDerivativeStrip6 t ht (by linarith only [h5]) h6
  by_cases h7 : t≤(445/512 : ℝ)
  · exact cyclicDerivativeStrip7 t ht (by linarith only [h6]) h7
  by_cases h8 : t≤(7/8 : ℝ)
  · exact cyclicDerivativeStrip8 t ht (by linarith only [h7]) h8
  by_cases h9 : t≤(227/256 : ℝ)
  · exact cyclicDerivativeStrip9 t ht (by linarith only [h8]) h9
  by_cases h10 : t≤(115/128 : ℝ)
  · exact cyclicDerivativeStrip10 t ht (by linarith only [h9]) h10
  by_cases h11 : t≤(59/64 : ℝ)
  · exact cyclicDerivativeStrip11 t ht (by linarith only [h10]) h11
  by_cases h12 : t≤(31/32 : ℝ)
  · exact cyclicDerivativeStrip12 t ht (by linarith only [h11]) h12
  by_cases h13 : t≤(17/16 : ℝ)
  · exact cyclicDerivativeStrip13 t ht (by linarith only [h12]) h13
  by_cases h14 : t≤(5/4 : ℝ)
  · exact cyclicDerivativeStrip14 t ht (by linarith only [h13]) h14
  by_cases h15 : t≤(23/16 : ℝ)
  · exact cyclicDerivativeStrip15 t ht (by linarith only [h14]) h15
  by_cases h16 : t≤(13/8 : ℝ)
  · exact cyclicDerivativeStrip16 t ht (by linarith only [h15]) h16
  exact cyclicDerivativeStrip17 t ht (by linarith only [h16]) ht.2

theorem cyclicConstant_derivative_upper_300_cellNoncyclic303d100To76d25 {q : ℝ} (hq : 1<q) (hU : q≤(76/25 : ℝ)) :
    cyclicConstant q≤(55349/50000 : ℝ) :=
  (HlawkaSchatten.MiddlePrimal.cyclicConstant_monotone_exponent hq hU).trans capAt300CellNoncyclic303d100To76d25

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false

theorem stationary300_inputs_noncyclic303d100to76d25_by_row_floor {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P) orders signs) :
    OrderedChart p (110347/100000 : ℝ) (2488467/1000000 : ℝ) (695879/1000000 : ℝ) (pairOrbitRow P) orders signs ∧
    (∀ i : Fin 3, (27/1000:ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i)) ∧
    PairMinimumGradientContext p (cyclicConstant p) κ P ∧
    (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*cyclicConstant p-1)) ∧
    (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*cyclicConstant p-1)) := by
  have hp : 1<p := by linarith only [hL]
  have wideL : (3:ℝ)≤p := (by norm_num : (3:ℝ)≤(303/100 : ℝ)).trans hL
  have wideU : p≤31/10 := hU.trans (by norm_num)
  have floor (i : Fin 3) : (27/1000 : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
      lpNorm p (pairOrbitRow P i) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (lpNorm_nonneg p _)).trans
      (Hlawka290.bridge_stationary_row_floor wideL wideU failure ordered i)
  have scalar := affine_scalar_bandLower300Noncyclic303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have kLower := kBound.le
  have fixed := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans_le kLower).le kLower
    hq₀ hq₁ envelope (by norm_num) main ordered failure.negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at fixed
  have hA : (2488467/1000000 : ℝ)<3 := by norm_num
  have context := pairMinimumGradientContext_of_chart hp hk (hk.trans_le kLower) hA fixed
    failure.negative failure.cost failure.minimum
  have sumEq := fixed.raw.sum
  rw [Fin.sum_univ_three] at sumEq
  have total : lpNorm p (pairOrbitTotal P)≤(829489/1000000 : ℝ)*
      (lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2)) := by
    rw [sumEq,←pairOrbit_total_eq]
    linarith only [fixed.raw.total_cap]
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(5225335931909/5000000000000 : ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have κLower := pairOrbitMultiplier_lower_of_band (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
    (by norm_num) (by linarith only [hL]) hU ordinary hk.le kLower hq₀.le
    comparison P failure.mass failure.cost total
  have upper := cyclicConstant_derivative_upper_300_cellNoncyclic303d100To76d25 hp hU
  have coeff := pair_minimum_stationary_factors hk kLower upper (by positivity) κLower hκ
  norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at coeff ⊢
  exact ⟨fixed,floor,context,coeff.1,coeff.2⟩

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P) orders signs) :
    OrderedChart p (110347/100000 : ℝ) (2488467/1000000 : ℝ) (695879/1000000 : ℝ) (pairOrbitRow P) orders signs ∧
    (∀ i : Fin 3, (27/1000:ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i)) ∧
    PairMinimumGradientContext p (cyclicConstant p) κ P ∧
    (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*cyclicConstant p-1)) ∧
    (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*cyclicConstant p-1)) :=
  stationary300_inputs_noncyclic303d100to76d25_by_row_floor hL hU ordinary hκ failure ordered

#print axioms solution
