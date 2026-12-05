-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_inputs_08
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:17:58.98418+00:00
-- url     : https://prove2.me/submissions/26ad47f6-a6eb-415c-9de9-3225c68cd0a9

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
    (14009/12500 : ℝ)<cyclicRatio (77/25 : ℝ) (85317/100000 : ℝ) ∧
    scalarEnvelope (77/25 : ℝ) (405153/500000 : ℝ)<cyclicRatio (77/25 : ℝ) (85317/100000 : ℝ) ∧
    (699987/1000000 : ℝ)*(3:ℝ)^(1/(77/25 : ℝ))≤1 := by
  let v0 : ℝ := (77/25 : ℝ)
  have h0 : (⟨(77/25:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77/25:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (85317/100000 : ℝ)
  have h8 : (⟨(85317/100000:ℚ), (85317/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85317/100000:ℚ)
  let v10 : ℝ := (14683/100000 : ℝ)
  have h10 : (⟨(14683/100000:ℚ), (14683/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14683/100000:ℚ)
  let v12 : ℝ := (114683/100000 : ℝ)
  have h12 : (⟨(114683/100000:ℚ), (114683/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114683/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(25/77:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (405153/500000 : ℝ)
  have h16 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (405153/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6131822489527/10000000000000:ℚ), (613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85317/100000:ℚ) (6131822489527,6131822489530)) (right:=powerIntervalFromScaled (85317/100000:ℚ) (6131822489527,6131822489530)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(27151234473/10000000000000:ℚ), (6787808619/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14683/100000:ℚ) (27151234473,27151234476)) (right:=powerIntervalFromScaled (14683/100000:ℚ) (27151234473,27151234476)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(84561443244909/10000000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84561443244909,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (84561443244909,84561443244912)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2615827449661/5000000000000:ℚ), (209266195973/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (5231654899322,5231654899325)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (5231654899322,5231654899325)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26131822489527/10000000000000:ℚ), (2613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(27151234473/5000000000000:ℚ), (6787808619/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(16923149142771/2000000000000:ℚ), (10576968214233/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7615827449661/5000000000000:ℚ), (609266195973/400000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7615827449661/10000000000000:ℚ), (7615827449663/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13659811541129/10000000000000:ℚ), (3414952885283/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26131822489527/10000000000000:ℚ) (13659811541129,13659811541132)) (right:=powerIntervalFromScaled (2613182248953/1000000000000:ℚ) (13659811541129,13659811541132)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20004169004093/10000000000000:ℚ), (312565140689/156250000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16923149142771/2000000000000:ℚ) (20004169004093,20004169004096)) (right:=powerIntervalFromScaled (10576968214233/1250000000000:ℚ) (20004169004093,20004169004096)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4576847731527/5000000000000:ℚ), (9153695463057/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7615827449661/10000000000000:ℚ) (9153695463054,9153695463057)) (right:=powerIntervalFromScaled (7615827449663/10000000000000:ℚ) (9153695463054,9153695463057)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(2928908490993/2000000000000:ℚ), (14644542454971/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14285962253249/10000000000000:ℚ), (3571490563313/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14285962253252)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14285962253252)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16383570090893/10000000000000:ℚ), (16383570090897/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5461190030297/10000000000000:ℚ), (5461190030299/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(999499519787/2500000000000:ℚ), (3997998079151/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5355457545029/10000000000000:ℚ), (1071091509007/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(846304536943/10000000000000:ℚ), (423152268473/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6002001920849/10000000000000:ℚ), (1500500480213/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(11207262629527/10000000000000:ℚ), (5603631314773/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(94847/500000:ℚ), (94847/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(846304536943/5000000000000:ℚ), (423152268473/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(2801798757403/2500000000000:ℚ), (11207195029653/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (11207262629527/10000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(11207195029653/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3571490563313/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(85317/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num] using ((by norm_num : (14009/12500 : ℝ)<(11207262629527/10000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (11207195029653/10000000000000 : ℝ)<(11207262629527/10000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem rateCell0 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
    0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (85317/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (85317/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (85317/100000 : ℝ) := by
  have hpI : (⟨(77/25:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (85317/100000 : ℝ)
  have h6 : (⟨(85317/100000:ℚ), (85317/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85317/100000:ℚ)
  let v8 : ℝ := (14683/100000 : ℝ)
  have h8 : (⟨(14683/100000:ℚ), (14683/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14683/100000:ℚ)
  let v10 : ℝ := (114683/100000 : ℝ)
  have h10 : (⟨(114683/100000:ℚ), (114683/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114683/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/309:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (405153/500000 : ℝ)
  have h14 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (405153/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (25/77 : ℝ)
  have h18 : (⟨(25/77:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/77:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23793:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(612209309981/1000000000000:ℚ), (613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85317/100000:ℚ) (6122093099810,6131822489530)) (right:=powerIntervalFromScaled (85317/100000:ℚ) (6122093099810,6131822489530)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(3329413539/1250000000000:ℚ), (6787808619/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14683/100000:ℚ) (26635308312,27151234476)) (right:=powerIntervalFromScaled (14683/100000:ℚ) (26635308312,27151234476)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(84561443244909/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84561443244909,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (84561443244909,85149614596270)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5220662027899/10000000000000:ℚ), (209266195973/400000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (5220662027899,5231654899325)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (5220662027899,5231654899325)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(2612209309981/1000000000000:ℚ), (2613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(3329413539/625000000000:ℚ), (6787808619/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(84614713861533/10000000000000:ℚ), (42601958532611/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15220662027899/10000000000000:ℚ), (609266195973/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7610331013949/10000000000000:ℚ), (7615827449663/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6822193619641/5000000000000:ℚ), (3414952885283/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2612209309981/1000000000000:ℚ) (13644387239282,13658160094673)) (right:=powerIntervalFromScaled (2613182248953/1000000000000:ℚ) (13646031681008,13659811541132)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19959253816973/10000000000000:ℚ), (20049209782529/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84614713861533/10000000000000:ℚ) (19959253816973,20004089801768)) (right:=powerIntervalFromScaled (42601958532611/5000000000000:ℚ) (20004126812747,20049209782529)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1143943753319/1250000000000:ℚ), (4578157688647/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7610331013949/10000000000000:ℚ) (9151550026552,9154176271075)) (right:=powerIntervalFromScaled (7615827449663/10000000000000:ℚ) (9153695463054,9156315377294)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7305830595419/5000000000000:ℚ), (7347053931747/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(1783685106577/1250000000000:ℚ), (3571490563313/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14285962253252)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14285962253252)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(3272933745241/2000000000000:ℚ), (16383570090897/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5454889575401/10000000000000:ℚ), (5461190030299/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3993385676643/10000000000000:ℚ), (4002517617337/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2652946068253/5000000000000:ℚ), (2694169404581/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(421842311353/5000000000000:ℚ), (106056246681/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-99247784217/625000000000:ℚ), (-1587964547471/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨85317, 50000, -1⟩ ⟨85317, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-973711672477/10000000000000:ℚ), (-972166679881/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-1504384533977/5000000000000:ℚ), (-2994273374033/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-575905050269/5000000000000:ℚ), (-114583411671/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(2400490855483/2500000000000:ℚ), (1200710913903/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨2612209309981, 2000000000000, 1⟩ ⟨2613182248953, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-5378748705881/5000000000000:ℚ), (-5373898769321/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-19184798240073/10000000000000:ℚ), (-2398099780009/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨14683, 12500, -3⟩ ⟨14683, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-2604454777/500000000000:ℚ), (-25549650801/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-2604454777/250000000000:ℚ), (-25549650801/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(14653381492321/2500000000000:ℚ), (7377651910397/1250000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(14627336944551/2500000000000:ℚ), (14729754169993/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(45052197789217/2500000000000:ℚ), (91029880770557/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10575147092059/5000000000000:ℚ), (21516324198537/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(5338807703021/2500000000000:ℚ), (5356155786821/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨84614713861533, 80000000000000, 3⟩ ⟨42601958532611, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-137164481583/5000000000000:ℚ), (161093386453/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(228625474919/10000000000000:ℚ), (5958133701/250000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(18259793937/2000000000000:ℚ), (95390140419/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(12110562133/2500000000000:ℚ), (12849859891/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(5997482382663/10000000000000:ℚ), (6006614323357/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8763318057349/10000000000000:ℚ), (4413091938091/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(2618367143869/2500000000000:ℚ), (2183718159643/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4589116814527/5000000000000:ℚ), (1204618625673/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(4613337938793/5000000000000:ℚ), (2422087111237/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2815249136423/10000000000000:ℚ), (2903419512233/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15889326083797/5000000000000:ℚ), (1376552905333/400000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-105171662439/500000000000:ℚ), (-2103433248779/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨405153, 250000, -1⟩ ⟨405153, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1100443686139/10000000000000:ℚ), (-274532852253/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-340037099017/1000000000000:ℚ), (-845561184939/2500000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(52/25:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1610706951417/2500000000000:ℚ), (6456394126817/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (6442827805668,6456394126817)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (6442827805668,6456394126817)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-340037099017/1000000000000:ℚ), (-845561184939/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7610331013949/5000000000000:ℚ), (7615827449663/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-446809867263/2000000000000:ℚ), (-2220536614117/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2730784248327/10000000000000:ℚ), (-1361782260279/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7610331013949, 5000000000000, -1⟩ ⟨7615827449663, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(489515184243/10000000000000:ℚ), (51024763421/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(94847/500000:ℚ), (94847/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(108499633171/625000000000:ℚ), (1736898089181/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(3399181947/400000000000:ℚ), (88624814087/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(3399181947/400000000000:ℚ), (88624814087/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(71180374259/10000000000000:ℚ), (14397347149/2000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(71180374259/5000000000000:ℚ), (14397347149/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(59024449293/100000000000:ℚ), (622536865039/1000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (405153/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7347053931747/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4578157688647/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15889326083797/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(622536865039/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(405153/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7347053931747/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4578157688647/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15889326083797/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (622536865039/1000000000000 : ℝ)≤(15889326083797/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300Noncyclic77d25To309d100 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
    1<affineFrameK (77/25 : ℝ) (14009/12500 : ℝ) (0 : ℝ) p ∧ affineFrameK (77/25 : ℝ) (14009/12500 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (699987/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (77/25 : ℝ) (309/100 : ℝ),
      0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (85317/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (85317/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (85317/100000 : ℝ) := by
    intro x hx
    exact rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ anchorFacts.1 anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(77/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))).trans anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private theorem cyclicSlopeBound0 (t : ℝ) (htI : (⟨(1/2:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-164866300631/625000000000:ℚ), (-43139901269/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(293600859129/2500000000000:ℚ), (196359839333/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (1174403436516,1174403436519)) (right:=powerIntervalFromScaled (11/16:ℚ) (3141757429325,3141757429328)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(5293600859129/2500000000000:ℚ), (1446359839333/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(2549590945333/2000000000000:ℚ), (13119812159697/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5293600859129/2500000000000:ℚ) (12747954726665,12747954726668)) (right:=powerIntervalFromScaled (1446359839333/625000000000:ℚ) (13119812159694,13119812159697)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(54968838791/2000000000000:ℚ), (1174403436519/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (274844193955,274844193958)) (right:=powerIntervalFromScaled (1/2:ℚ) (1174403436516,1174403436519)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(54968838791/1000000000000:ℚ), (1174403436519/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85699302984177/10000000000000:ℚ), (21874605367327/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2004169266163/1000000000000:ℚ), (10088449952497/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85699302984177/10000000000000:ℚ) (20041692661630,20041692661633)) (right:=powerIntervalFromScaled (21874605367327/2500000000000:ℚ) (20176899904991,20176899904994)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1174403436517/5000000000000:ℚ), (4569828988113/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (2348806873034,2348806873037)) (right:=powerIntervalFromScaled (11/16:ℚ) (4569828988110,4569828988113)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(33220079441/20000000000:ℚ), (8819393581117/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2549590945333/2000000000000:ℚ) (16610039720500,16610039720503)) (right:=powerIntervalFromScaled (13119812159697/10000000000000:ℚ) (17638787162231,17638787162234)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1331614725791/10000000000000:ℚ), (1375622534627/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/2:ℚ), (-5/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/2 : ℝ)
  have h46 : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/2:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(1174403436517/5000000000000:ℚ), (2348806873037/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/2:ℚ) (2348806873034,2348806873037)) (right:=powerIntervalFromScaled (1/2:ℚ) (2348806873034,2348806873037)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-2348806873037/10000000000000:ℚ), (-1174403436517/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/2 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-2348806873037/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/16 : ℝ)
  have h58 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(43975071033/500000000000:ℚ), (879501420663/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (879501420660,879501420663)) (right:=powerIntervalFromScaled (5/16:ℚ) (879501420660,879501420663)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-879501420663/10000000000000:ℚ), (-43975071033/500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/16 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-43975071033/500000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/2 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-2348806873037/10000000000000:ℚ), (-43975071033/500000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-2348806873037/5000000000000:ℚ), (-43975071033/250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(42760511515189/10000000000000:ℚ), (8673128367721/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2004169266163/1000000000000:ℚ) (42760511515189,42760511515192)) (right:=powerIntervalFromScaled (10088449952497/5000000000000:ℚ) (43365641838602,43365641838605)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-21971737847/200000000000:ℚ), (-81124261823/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1662600882033/10000000000000:ℚ), (858773635917/2500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-308779817833/2500000000000:ℚ), (-456031925411/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(529658201861/2500000000000:ℚ), (934042763/2000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-164866300631/625000000000:ℚ), (-43139901269/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound0 (t : ℝ) (htI : (⟨(11/16:ℚ), (11/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(91296317503/10000000000000:ℚ), (22824079379/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(125670297173/400000000000:ℚ), (196359839333/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3141757429325,3141757429328)) (right:=powerIntervalFromScaled (11/16:ℚ) (3141757429325,3141757429328)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(925670297173/400000000000:ℚ), (1446359839333/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13119812159693/10000000000000:ℚ), (13119812159697/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (925670297173/400000000000:ℚ) (13119812159693,13119812159696)) (right:=powerIntervalFromScaled (1446359839333/625000000000:ℚ) (13119812159694,13119812159697)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(54968838791/2000000000000:ℚ), (137422096979/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (274844193955,274844193958)) (right:=powerIntervalFromScaled (5/16:ℚ) (274844193955,274844193958)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(54968838791/1000000000000:ℚ), (137422096979/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85699302984177/10000000000000:ℚ), (42849651492093/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2004169266163/1000000000000:ℚ), (10020846330817/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85699302984177/10000000000000:ℚ) (20041692661630,20041692661633)) (right:=powerIntervalFromScaled (42849651492093/5000000000000:ℚ) (20041692661631,20041692661634)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8190436335053/5000000000000:ℚ), (511902270941/312500000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22532474225617/10000000000000:ℚ), (11266237112811/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1537900388879/2500000000000:ℚ), (-1230320311101/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(21/16:ℚ), (21/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(9364346809529/5000000000000:ℚ), (18728693619063/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(6242897873019/10000000000000:ℚ), (6242897873021/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(91296317503/10000000000000:ℚ), (22824079379/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip0 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (1/2 : ℝ)≤t) (hhi : t≤(11/16 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (1/2 : ℝ) (11/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound0 (11/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (91296317503/10000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (11/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(1/2 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound0 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(-43139901269/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound1 (t : ℝ) (htI : (⟨(11/16:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-1438673737051/10000000000000:ℚ), (-3361203323/500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(125670297173/400000000000:ℚ), (116589973197/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (3141757429325,3141757429328)) (right:=powerIntervalFromScaled (25/32:ℚ) (4663598927877,4663598927880)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(925670297173/400000000000:ℚ), (616589973197/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13119812159693/10000000000000:ℚ), (837064891927/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (925670297173/400000000000:ℚ) (13119812159693,13119812159696)) (right:=powerIntervalFromScaled (616589973197/250000000000:ℚ) (13393038270829,13393038270832)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(91293427119/10000000000000:ℚ), (137422096979/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (91293427119,91293427122)) (right:=powerIntervalFromScaled (5/16:ℚ) (274844193955,274844193958)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(91293427119/5000000000000:ℚ), (137422096979/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(17066440290101/2000000000000:ℚ), (42849651492093/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2001386895241/1000000000000:ℚ), (10020846330817/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17066440290101/2000000000000:ℚ) (20013868952410,20013868952413)) (right:=powerIntervalFromScaled (42849651492093/5000000000000:ℚ) (20041692661631,20041692661634)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(456982898811/1000000000000:ℚ), (2984703313843/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/16:ℚ) (4569828988110,4569828988113)) (right:=powerIntervalFromScaled (25/32:ℚ) (5969406627683,5969406627686)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(17638787162219/10000000000000:ℚ), (460380953693/250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13119812159693/10000000000000:ℚ) (17638787162219,17638787162222)) (right:=powerIntervalFromScaled (837064891927/625000000000:ℚ) (18415238147717,18415238147720)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(2481547591973/10000000000000:ℚ), (1692125023333/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/16:ℚ), (-7/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/16 : ℝ)
  have h46 : (⟨(5/16:ℚ), (5/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(43975071033/500000000000:ℚ), (879501420663/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/16:ℚ) (879501420660,879501420663)) (right:=powerIntervalFromScaled (5/16:ℚ) (879501420660,879501420663)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-879501420663/10000000000000:ℚ), (-43975071033/500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/16 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-879501420663/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (7/32 : ℝ)
  have h58 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(417341381123/10000000000000:ℚ), (208670690563/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (417341381123,417341381126)) (right:=powerIntervalFromScaled (7/32:ℚ) (417341381123,417341381126)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-208670690563/5000000000000:ℚ), (-417341381123/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-7/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-417341381123/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-7/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-879501420663/10000000000000:ℚ), (-417341381123/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-879501420663/5000000000000:ℚ), (-417341381123/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(42636534521831/10000000000000:ℚ), (4276051151521/1000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2001386895241/1000000000000:ℚ) (42636534521831,42636534521834)) (right:=powerIntervalFromScaled (10020846330817/5000000000000:ℚ) (42760511515207,42760511515210)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-412557648283/10000000000000:ℚ), (-39039886693/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(3098361061433/10000000000000:ℚ), (2112719619133/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-115957578203/2500000000000:ℚ), (-13716176191/625000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(3317819880489/10000000000000:ℚ), (2344634775539/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-1438673737051/10000000000000:ℚ), (-3361203323/500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound1 (t : ℝ) (htI : (⟨(25/32:ℚ), (25/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(889793699/500000000000:ℚ), (17795873993/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(4663598927877/10000000000000:ℚ), (116589973197/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (4663598927877,4663598927880)) (right:=powerIntervalFromScaled (25/32:ℚ) (4663598927877,4663598927880)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(24663598927877/10000000000000:ℚ), (616589973197/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13393038270829/10000000000000:ℚ), (837064891927/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24663598927877/10000000000000:ℚ) (13393038270829,13393038270832)) (right:=powerIntervalFromScaled (616589973197/250000000000:ℚ) (13393038270829,13393038270832)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(91293427119/10000000000000:ℚ), (45646713561/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (91293427119,91293427122)) (right:=powerIntervalFromScaled (7/32:ℚ) (91293427119,91293427122)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(91293427119/5000000000000:ℚ), (45646713561/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(17066440290101/2000000000000:ℚ), (42666100725257/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2001386895241/1000000000000:ℚ), (10006934476207/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17066440290101/2000000000000:ℚ) (20013868952410,20013868952413)) (right:=powerIntervalFromScaled (42666100725257/5000000000000:ℚ) (20013868952411,20013868952414)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8361005931713/5000000000000:ℚ), (16722011863431/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(4500238517163/2000000000000:ℚ), (22501192585821/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1155836144479/2000000000000:ℚ), (-361198795149/625000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(39/32:ℚ), (39/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(139127438313/80000000000:ℚ), (1739092978913/1000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(46375812771/80000000000:ℚ), (5796976596377/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(889793699/500000000000:ℚ), (17795873993/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip1 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (11/16 : ℝ)≤t) (hhi : t≤(25/32 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (11/16 : ℝ) (25/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound1 (25/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (889793699/500000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (25/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(11/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound1 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(-3361203323/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound2 (t : ℝ) (htI : (⟨(25/32:ℚ), (103/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-584300415243/10000000000000:ℚ), (-231105387023/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(25/128:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(25/128:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(4663598927877/10000000000000:ℚ), (5109615471111/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (4663598927877,4663598927880)) (right:=powerIntervalFromScaled (103/128:ℚ) (5109615471108,5109615471111)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(24663598927877/10000000000000:ℚ), (25109615471111/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13393038270829/10000000000000:ℚ), (3367736368903/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (24663598927877/10000000000000:ℚ) (13393038270829,13393038270832)) (right:=powerIntervalFromScaled (25109615471111/10000000000000:ℚ) (13470945475609,13470945475612)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(64321449173/10000000000000:ℚ), (45646713561/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/128:ℚ) (64321449173,64321449176)) (right:=powerIntervalFromScaled (7/32:ℚ) (91293427119,91293427122)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(64321449173/5000000000000:ℚ), (45646713561/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85278257494613/10000000000000:ℚ), (42666100725257/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20009773562229/10000000000000:ℚ), (10006934476207/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85278257494613/10000000000000:ℚ) (20009773562229,20009773562232)) (right:=powerIntervalFromScaled (42666100725257/5000000000000:ℚ) (20013868952411,20013868952414)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(5969406627683/10000000000000:ℚ), (198431668781/312500000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/32:ℚ) (5969406627683,5969406627686)) (right:=powerIntervalFromScaled (103/128:ℚ) (6349813400989,6349813400992)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(4603809536927/2500000000000:ℚ), (931991578341/500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13393038270829/10000000000000:ℚ) (18415238147708,18415238147711)) (right:=powerIntervalFromScaled (3367736368903/2500000000000:ℚ) (18639831566817,18639831566820)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3202500304943/10000000000000:ℚ), (53877030313/156250000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-7/32:ℚ), (-25/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (7/32 : ℝ)
  have h46 : (⟨(7/32:ℚ), (7/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(417341381123/10000000000000:ℚ), (208670690563/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/32:ℚ) (417341381123,417341381126)) (right:=powerIntervalFromScaled (7/32:ℚ) (417341381123,417341381126)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-208670690563/5000000000000:ℚ), (-417341381123/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-7/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-208670690563/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (25/128 : ℝ)
  have h58 : (⟨(25/128:ℚ), (25/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(329325819769/10000000000000:ℚ), (82331454943/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/128:ℚ) (329325819769,329325819772)) (right:=powerIntervalFromScaled (25/128:ℚ) (329325819769,329325819772)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-82331454943/2500000000000:ℚ), (-329325819769/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-25/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-329325819769/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-7/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-25/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-208670690563/5000000000000:ℚ), (-329325819769/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-208670690563/2500000000000:ℚ), (-329325819769/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(665910970561/156250000000:ℚ), (10659133630463/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20009773562229/10000000000000:ℚ) (42618302115904,42618302115907)) (right:=powerIntervalFromScaled (10006934476207/5000000000000:ℚ) (42636534521849,42636534521852)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-195850777909/10000000000000:ℚ), (-7724028781/500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(3998513780739/10000000000000:ℚ), (4305197117927/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-55047778147/2500000000000:ℚ), (-86839710779/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4172193202297/10000000000000:ℚ), (905077646103/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-584300415243/10000000000000:ℚ), (-231105387023/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound2 (t : ℝ) (htI : (⟨(103/128:ℚ), (103/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(8191739691/10000000000000:ℚ), (1638347941/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(25/128:ℚ), (25/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(25/128:ℚ), (25/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1277403867777/2500000000000:ℚ), (5109615471111/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103/128:ℚ) (5109615471108,5109615471111)) (right:=powerIntervalFromScaled (103/128:ℚ) (5109615471108,5109615471111)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6277403867777/2500000000000:ℚ), (25109615471111/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1683868184451/1250000000000:ℚ), (3367736368903/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6277403867777/2500000000000:ℚ) (13470945475608,13470945475611)) (right:=powerIntervalFromScaled (25109615471111/10000000000000:ℚ) (13470945475609,13470945475612)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(64321449173/10000000000000:ℚ), (8040181147/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/128:ℚ) (64321449173,64321449176)) (right:=powerIntervalFromScaled (25/128:ℚ) (64321449173,64321449176)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(64321449173/5000000000000:ℚ), (8040181147/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85278257494613/10000000000000:ℚ), (42639128747311/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20009773562229/10000000000000:ℚ), (20009773562233/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85278257494613/10000000000000:ℚ) (20009773562229,20009773562232)) (right:=powerIntervalFromScaled (42639128747311/5000000000000:ℚ) (20009773562230,20009773562233)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(672771347321/400000000000:ℚ), (16819283683031/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11248294110271/5000000000000:ℚ), (5624147055137/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5677304537523/10000000000000:ℚ), (-5677304537511/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(153/128:ℚ), (153/128:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(8528244415821/5000000000000:ℚ), (17056488831647/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2842748138607/5000000000000:ℚ), (177671758663/312500000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(8191739691/10000000000000:ℚ), (1638347941/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip2 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (25/32 : ℝ)≤t) (hhi : t≤(103/128 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (25/32 : ℝ) (103/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound2 (103/128 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (8191739691/10000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (103/128 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(25/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound2 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(-231105387023/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound3 (t : ℝ) (htI : (⟨(103/128:ℚ), (53/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-423617545951/10000000000000:ℚ), (-66329265113/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(11/64:ℚ), (25/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/64:ℚ), (25/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1277403867777/2500000000000:ℚ), (1116725191233/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103/128:ℚ) (5109615471108,5109615471111)) (right:=powerIntervalFromScaled (53/64:ℚ) (5583625956162,5583625956165)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6277403867777/2500000000000:ℚ), (5116725191233/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(1683868184451/1250000000000:ℚ), (13552723204789/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6277403867777/2500000000000:ℚ) (13470945475608,13470945475611)) (right:=powerIntervalFromScaled (5116725191233/2000000000000:ℚ) (13552723204786,13552723204789)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(43331854631/10000000000000:ℚ), (8040181147/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (43331854631,43331854634)) (right:=powerIntervalFromScaled (25/128:ℚ) (64321449173,64321449176)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(43331854631/5000000000000:ℚ), (8040181147/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85236278305529/10000000000000:ℚ), (42639128747311/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10003292658437/5000000000000:ℚ), (20009773562233/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85236278305529/10000000000000:ℚ) (20006585316874,20006585316877)) (right:=powerIntervalFromScaled (42639128747311/5000000000000:ℚ) (20009773562230,20009773562233)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6349813400989/10000000000000:ℚ), (1685622930163/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103/128:ℚ) (6349813400989,6349813400992)) (right:=powerIntervalFromScaled (53/64:ℚ) (6742491720649,6742491720652)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(3727966313361/2000000000000:ℚ), (9438555473167/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1683868184451/1250000000000:ℚ) (18639831566805,18639831566808)) (right:=powerIntervalFromScaled (13552723204789/10000000000000:ℚ) (18877110946331,18877110946334)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3363763352899/10000000000000:ℚ), (452156159277/1250000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-25/128:ℚ), (-11/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (25/128 : ℝ)
  have h46 : (⟨(25/128:ℚ), (25/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(329325819769/10000000000000:ℚ), (82331454943/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25/128:ℚ) (329325819769,329325819772)) (right:=powerIntervalFromScaled (25/128:ℚ) (329325819769,329325819772)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-82331454943/2500000000000:ℚ), (-329325819769/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-25/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-82331454943/2500000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (11/64 : ℝ)
  have h58 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(25211260877/1000000000000:ℚ), (252112608773/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (252112608770,252112608773)) (right:=powerIntervalFromScaled (11/64:ℚ) (252112608770,252112608773)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-252112608773/10000000000000:ℚ), (-25211260877/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-11/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-25211260877/1000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-25/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-11/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-82331454943/2500000000000:ℚ), (-25211260877/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-82331454943/1250000000000:ℚ), (-25211260877/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(42604111074177/10000000000000:ℚ), (1704732084637/400000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10003292658437/5000000000000:ℚ) (42604111074177,42604111074180)) (right:=powerIntervalFromScaled (20009773562233/10000000000000:ℚ) (42618302115922,42618302115925)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-77299070787/5000000000000:ℚ), (-739449357/62500000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(839972074379/2000000000000:ℚ), (564544094227/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-173811598609/10000000000000:ℚ), (-66507849847/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4332876071589/10000000000000:ℚ), (187606574097/400000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-423617545951/10000000000000:ℚ), (-66329265113/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound3 (t : ℝ) (htI : (⟨(53/64:ℚ), (53/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(15001891/62500000000:ℚ), (600075643/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2791812978081/5000000000000:ℚ), (1116725191233/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (5583625956162,5583625956165)) (right:=powerIntervalFromScaled (53/64:ℚ) (5583625956162,5583625956165)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12791812978081/5000000000000:ℚ), (5116725191233/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(2710544640957/2000000000000:ℚ), (13552723204789/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12791812978081/5000000000000:ℚ) (13552723204785,13552723204788)) (right:=powerIntervalFromScaled (5116725191233/2000000000000:ℚ) (13552723204786,13552723204789)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(43331854631/10000000000000:ℚ), (21665927317/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (43331854631,43331854634)) (right:=powerIntervalFromScaled (11/64:ℚ) (43331854631,43331854634)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(43331854631/5000000000000:ℚ), (21665927317/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85236278305529/10000000000000:ℚ), (42618139152769/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10003292658437/5000000000000:ℚ), (20006585316877/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85236278305529/10000000000000:ℚ) (20006585316874,20006585316877)) (right:=powerIntervalFromScaled (42618139152769/5000000000000:ℚ) (20006585316874,20006585316877)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8460694042283/5000000000000:ℚ), (4230347021143/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(4498600748011/2000000000000:ℚ), (22493003740059/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5571615655493/10000000000000:ℚ), (-5571615655483/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(75/64:ℚ), (75/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16722047874159/10000000000000:ℚ), (16722047874163/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5574015958053/10000000000000:ℚ), (1114803191611/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(15001891/62500000000:ℚ), (600075643/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip3 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (103/128 : ℝ)≤t) (hhi : t≤(53/64 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (103/128 : ℝ) (53/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound3 (53/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (15001891/62500000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (53/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(103/128 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound3 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(-66329265113/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound4 (t : ℝ) (htI : (⟨(53/64:ℚ), (215/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-52771651893/2500000000000:ℚ), (-7730033527/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(41/256:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(41/256:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2791812978081/5000000000000:ℚ), (233256277041/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (5583625956162,5583625956165)) (right:=powerIntervalFromScaled (215/256:ℚ) (5831406926022,5831406926025)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12791812978081/5000000000000:ℚ), (1033256277041/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(2710544640957/2000000000000:ℚ), (13595063783939/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12791812978081/5000000000000:ℚ) (13552723204785,13552723204788)) (right:=powerIntervalFromScaled (1033256277041/400000000000:ℚ) (13595063783936,13595063783939)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(6967398009/2000000000000:ℚ), (21665927317/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (34836990045,34836990048)) (right:=powerIntervalFromScaled (11/64:ℚ) (43331854631,43331854634)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(6967398009/1000000000000:ℚ), (21665927317/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85219288576357/10000000000000:ℚ), (42618139152769/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2500661834377/1250000000000:ℚ), (20006585316877/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85219288576357/10000000000000:ℚ) (20005294675016,20005294675019)) (right:=powerIntervalFromScaled (42618139152769/5000000000000:ℚ) (20006585316874,20006585316877)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(6742491720649/10000000000000:ℚ), (6943442665407/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (53/64:ℚ) (6742491720649,6742491720652)) (right:=powerIntervalFromScaled (215/256:ℚ) (6943442665404,6943442665407)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(235963886829/125000000000:ℚ), (4750144489309/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2710544640957/2000000000000:ℚ) (18877110946320,18877110946323)) (right:=powerIntervalFromScaled (13595063783939/10000000000000:ℚ) (19000577957233,19000577957236)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3548571909667/10000000000000:ℚ), (1839116876823/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-11/64:ℚ), (-41/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (11/64 : ℝ)
  have h46 : (⟨(11/64:ℚ), (11/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(25211260877/1000000000000:ℚ), (252112608773/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11/64:ℚ) (252112608770,252112608773)) (right:=powerIntervalFromScaled (11/64:ℚ) (252112608770,252112608773)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-252112608773/10000000000000:ℚ), (-25211260877/1000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-11/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-252112608773/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (41/256 : ℝ)
  have h58 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(217518767121/10000000000000:ℚ), (54379691781/2500000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (217518767121,217518767124)) (right:=powerIntervalFromScaled (41/256:ℚ) (217518767121,217518767124)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-54379691781/2500000000000:ℚ), (-217518767121/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-41/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-217518767121/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-11/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-41/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-252112608773/10000000000000:ℚ), (-217518767121/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-252112608773/5000000000000:ℚ), (-217518767121/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(42598367062679/10000000000000:ℚ), (21302055537097/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2500661834377/1250000000000:ℚ) (42598367062679,42598367062682)) (right:=powerIntervalFromScaled (20006585316877/10000000000000:ℚ) (42604111074191,42604111074194)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-59183632181/5000000000000:ℚ), (-102111632721/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4430604943533/10000000000000:ℚ), (4592495535453/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-133077947977/10000000000000:ℚ), (-22960413287/2000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(284087938123/625000000000:ℚ), (472557348343/1000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-52771651893/2500000000000:ℚ), (-7730033527/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound4 (t : ℝ) (htI : (⟨(215/256:ℚ), (215/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(60996207/625000000000:ℚ), (975939323/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2915703463011/5000000000000:ℚ), (233256277041/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (5831406926022,5831406926025)) (right:=powerIntervalFromScaled (215/256:ℚ) (5831406926022,5831406926025)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12915703463011/5000000000000:ℚ), (1033256277041/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(26552858953/19531250000:ℚ), (13595063783939/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12915703463011/5000000000000:ℚ) (13595063783936,13595063783939)) (right:=powerIntervalFromScaled (1033256277041/400000000000:ℚ) (13595063783936,13595063783939)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(6967398009/2000000000000:ℚ), (1088655939/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (34836990045,34836990048)) (right:=powerIntervalFromScaled (41/256:ℚ) (34836990045,34836990048)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(6967398009/1000000000000:ℚ), (1088655939/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85219288576357/10000000000000:ℚ), (42609644288183/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2500661834377/1250000000000:ℚ), (20005294675019/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85219288576357/10000000000000:ℚ) (20005294675016,20005294675019)) (right:=powerIntervalFromScaled (42609644288183/5000000000000:ℚ) (20005294675016,20005294675019)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(16974252838071/10000000000000:ℚ), (678970113523/400000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11245776348613/5000000000000:ℚ), (22491552697231/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-137932496479/250000000000:ℚ), (-5517299859151/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(297/256:ℚ), (297/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16554827395417/10000000000000:ℚ), (8277413697711/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(689784474809/1250000000000:ℚ), (2759137899237/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(60996207/625000000000:ℚ), (975939323/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip4 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (53/64 : ℝ)≤t) (hhi : t≤(215/256 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (53/64 : ℝ) (215/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound4 (215/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (60996207/625000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (215/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(53/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound4 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(-7730033527/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound5 (t : ℝ) (htI : (⟨(215/256:ℚ), (433/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-102694269677/10000000000000:ℚ), (-12233096317/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(79/512:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(79/512:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(2915703463011/5000000000000:ℚ), (148951001969/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (5831406926022,5831406926025)) (right:=powerIntervalFromScaled (433/512:ℚ) (5958040078757,5958040078760)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(12915703463011/5000000000000:ℚ), (648951001969/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(26552858953/19531250000:ℚ), (13616596731629/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12915703463011/5000000000000:ℚ) (13595063783936,13595063783939)) (right:=powerIntervalFromScaled (648951001969/250000000000:ℚ) (13616596731626,13616596731629)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(31047278161/10000000000000:ℚ), (1088655939/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79/512:ℚ) (31047278161,31047278164)) (right:=powerIntervalFromScaled (41/256:ℚ) (34836990045,34836990048)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(31047278161/5000000000000:ℚ), (1088655939/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85211709152589/10000000000000:ℚ), (42609644288183/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20004718840329/10000000000000:ℚ), (20005294675019/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85211709152589/10000000000000:ℚ) (20004718840329,20004718840332)) (right:=powerIntervalFromScaled (42609644288183/5000000000000:ℚ) (20005294675016,20005294675019)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1735860666351/2500000000000:ℚ), (7045072795207/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (215/256:ℚ) (6943442665404,6943442665407)) (right:=powerIntervalFromScaled (433/512:ℚ) (7045072795204,7045072795207)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(2375072244653/1250000000000:ℚ), (2382941254557/1250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26552858953/19531250000:ℚ) (19000577957224,19000577957227)) (right:=powerIntervalFromScaled (13616596731629/10000000000000:ℚ) (19063530036453,19063530036456)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3642264917423/10000000000000:ℚ), (1853910131331/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-41/256:ℚ), (-79/512:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (41/256 : ℝ)
  have h46 : (⟨(41/256:ℚ), (41/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(217518767121/10000000000000:ℚ), (54379691781/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/256:ℚ) (217518767121,217518767124)) (right:=powerIntervalFromScaled (41/256:ℚ) (217518767121,217518767124)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-54379691781/2500000000000:ℚ), (-217518767121/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-41/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-54379691781/2500000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (79/512 : ℝ)
  have h58 : (⟨(79/512:ℚ), (79/512:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (79/512:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(25152225347/1250000000000:ℚ), (201217802779/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79/512:ℚ) (201217802776,201217802779)) (right:=powerIntervalFromScaled (79/512:ℚ) (201217802776,201217802779)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-201217802779/10000000000000:ℚ), (-25152225347/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-79/512 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-25152225347/1250000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-41/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-79/512 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-54379691781/2500000000000:ℚ), (-25152225347/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-54379691781/1250000000000:ℚ), (-25152225347/625000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(42595804436291/10000000000000:ℚ), (5324795882837/1250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20004718840329/10000000000000:ℚ) (42595804436291,42595804436294)) (right:=powerIntervalFromScaled (20005294675019/10000000000000:ℚ) (42598367062693,42598367062696)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-20426309117/2000000000000:ℚ), (-94472073297/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4547586285297/10000000000000:ℚ), (92588721343/200000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-114824454071/10000000000000:ℚ), (-53106531283/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4653799347863/10000000000000:ℚ), (4744260521221/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-102694269677/10000000000000:ℚ), (-12233096317/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound5 (t : ℝ) (htI : (⟨(433/512:ℚ), (433/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(638436109/10000000000000:ℚ), (319218061/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(79/512:ℚ), (79/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(79/512:ℚ), (79/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5958040078757/10000000000000:ℚ), (148951001969/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (433/512:ℚ) (5958040078757,5958040078760)) (right:=powerIntervalFromScaled (433/512:ℚ) (5958040078757,5958040078760)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(25958040078757/10000000000000:ℚ), (648951001969/250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(108932773853/80000000000:ℚ), (13616596731629/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25958040078757/10000000000000:ℚ) (13616596731625,13616596731628)) (right:=powerIntervalFromScaled (648951001969/250000000000:ℚ) (13616596731626,13616596731629)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(31047278161/10000000000000:ℚ), (7761819541/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79/512:ℚ) (31047278161,31047278164)) (right:=powerIntervalFromScaled (79/512:ℚ) (31047278161,31047278164)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(31047278161/5000000000000:ℚ), (7761819541/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85211709152589/10000000000000:ℚ), (42605854576299/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20004718840329/10000000000000:ℚ), (20004718840333/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85211709152589/10000000000000:ℚ) (20004718840329,20004718840332)) (right:=powerIntervalFromScaled (42605854576299/5000000000000:ℚ) (20004718840330,20004718840333)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(17001138015237/10000000000000:ℚ), (17001138015243/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(4498181059561/2000000000000:ℚ), (2249090529781/1000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5489767282573/10000000000000:ℚ), (-2744883641281/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(591/512:ℚ), (591/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(8235608578023/5000000000000:ℚ), (16471217156051/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2745202859341/5000000000000:ℚ), (1372601429671/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(638436109/10000000000000:ℚ), (319218061/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip5 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (215/256 : ℝ)≤t) (hhi : t≤(433/512 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (215/256 : ℝ) (433/512 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound5 (433/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (638436109/10000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (433/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_right hp (by norm_num : 0<(215/256 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound5 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(-12233096317/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound6 (t : ℝ) (htI : (⟨(433/512:ℚ), (109/128:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-59764774229/10000000000000:ℚ), (15473641271/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(19/128:ℚ), (79/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(19/128:ℚ), (79/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(5958040078757/10000000000000:ℚ), (190203758321/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (433/512:ℚ) (5958040078757,5958040078760)) (right:=powerIntervalFromScaled (109/128:ℚ) (6086520266269,6086520266272)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(25958040078757/10000000000000:ℚ), (815203758321/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(108932773853/80000000000:ℚ), (13638371262373/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25958040078757/10000000000000:ℚ) (13616596731625,13616596731628)) (right:=powerIntervalFromScaled (815203758321/312500000000:ℚ) (13638371262370,13638371262373)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(27546715311/10000000000000:ℚ), (7761819541/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (27546715311,27546715314)) (right:=powerIntervalFromScaled (79/512:ℚ) (31047278161,31047278164)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(27546715311/5000000000000:ℚ), (7761819541/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85204708026889/10000000000000:ℚ), (42605854576299/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(1000209345507/500000000000:ℚ), (20004718840333/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85204708026889/10000000000000:ℚ) (20004186910140,20004186910143)) (right:=powerIntervalFromScaled (42605854576299/5000000000000:ℚ) (20004718840330,20004718840333)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1761268198801/2500000000000:ℚ), (7147473340209/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (433/512:ℚ) (7045072795204,7045072795207)) (right:=powerIntervalFromScaled (109/128:ℚ) (7147473340206,7147473340209)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(19063530036441/10000000000000:ℚ), (19127298828017/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (108932773853/80000000000:ℚ) (19063530036441,19063530036444)) (right:=powerIntervalFromScaled (13638371262373/10000000000000:ℚ) (19127298828014,19127298828017)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1841627732841/5000000000000:ℚ), (749858323883/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-79/512:ℚ), (-19/128:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (79/512 : ℝ)
  have h46 : (⟨(79/512:ℚ), (79/512:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (79/512:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(25152225347/1250000000000:ℚ), (201217802779/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (79/512:ℚ) (201217802776,201217802779)) (right:=powerIntervalFromScaled (79/512:ℚ) (201217802776,201217802779)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-201217802779/10000000000000:ℚ), (-25152225347/1250000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-79/512 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-201217802779/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (19/128 : ℝ)
  have h58 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19/128:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(92788935789/5000000000000:ℚ), (185577871581/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (185577871578,185577871581)) (right:=powerIntervalFromScaled (19/128:ℚ) (185577871578,185577871581)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-185577871581/10000000000000:ℚ), (-92788935789/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-19/128 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-92788935789/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-79/512 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-19/128 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-201217802779/10000000000000:ℚ), (-92788935789/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-201217802779/5000000000000:ℚ), (-92788935789/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(42593437268713/10000000000000:ℚ), (42595804436311/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1000209345507/500000000000:ℚ) (42593437268713,42593437268716)) (right:=powerIntervalFromScaled (20004718840333/10000000000000:ℚ) (42595804436308,42595804436311)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-94483007563/10000000000000:ℚ), (-4356717147/500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(4598765444231/10000000000000:ℚ), (4681215544337/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-106225355743/10000000000000:ℚ), (-2449084977/250000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(4696728843311/10000000000000:ℚ), (59843011251/125000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-59764774229/10000000000000:ℚ), (15473641271/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound6 (t : ℝ) (htI : (⟨(869/1024:ℚ), (869/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(550949/9765625000:ℚ), (56417179/1000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(155/1024:ℚ), (155/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(155/1024:ℚ), (155/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3011024210651/5000000000000:ℚ), (1204409684261/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (869/1024:ℚ) (6022048421302,6022048421305)) (right:=powerIntervalFromScaled (869/1024:ℚ) (6022048421302,6022048421305)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(13011024210651/5000000000000:ℚ), (5204409684261/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13627453809711/10000000000000:ℚ), (2725490761943/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13011024210651/5000000000000:ℚ) (13627453809711,13627453809714)) (right:=powerIntervalFromScaled (5204409684261/2000000000000:ℚ) (13627453809712,13627453809715)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(29261600809/10000000000000:ℚ), (7315400203/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (155/1024:ℚ) (29261600809,29261600812)) (right:=powerIntervalFromScaled (155/1024:ℚ) (29261600809,29261600812)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(29261600809/5000000000000:ℚ), (7315400203/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(17041627559577/2000000000000:ℚ), (42604068898947/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10002223750159/5000000000000:ℚ), (10002223750161/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17041627559577/2000000000000:ℚ) (20004447500318,20004447500321)) (right:=powerIntervalFromScaled (42604068898947/5000000000000:ℚ) (20004447500319,20004447500322)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(4253673432163/2500000000000:ℚ), (8507346864329/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22490600235657/10000000000000:ℚ), (22490600235663/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5475906507011/10000000000000:ℚ), (-5475906506999/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1179/1024:ℚ), (1179/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16429412036361/10000000000000:ℚ), (8214706018183/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5476470678787/10000000000000:ℚ), (5476470678789/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(550949/9765625000:ℚ), (56417179/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip6 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (433/512 : ℝ)≤t) (hhi : t≤(109/128 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (433/512 : ℝ) (109/128 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound6 (869/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (550949/9765625000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (869/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(433/512 : ℝ)) hi
    (L:=(59764774229/10000000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound6 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-59764774229/10000000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(15473641271/5000000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((433/512 : ℝ)+(109/128 : ℝ))/2=(869/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound7 (t : ℝ) (htI : (⟨(109/128:ℚ), (439/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-3305295623/2000000000000:ℚ), (18608886197/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(73/512:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(73/512:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6086520266269/10000000000000:ℚ), (194276920051/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (6086520266269,6086520266272)) (right:=powerIntervalFromScaled (439/512:ℚ) (6216861441629,6216861441632)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26086520266269/10000000000000:ℚ), (819276920051/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13638371262369/10000000000000:ℚ), (6830193597433/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26086520266269/10000000000000:ℚ) (13638371262369,13638371262372)) (right:=powerIntervalFromScaled (819276920051/312500000000:ℚ) (13660387194863,13660387194866)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(6080838469/2500000000000:ℚ), (13773357657/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (24323353876,24323353879)) (right:=powerIntervalFromScaled (19/128:ℚ) (27546715311,27546715314)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(6080838469/1250000000000:ℚ), (13773357657/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85198261304019/10000000000000:ℚ), (42602354013449/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001848538059/5000000000000:ℚ), (312565420471/156250000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85198261304019/10000000000000:ℚ) (20003697076118,20003697076121)) (right:=powerIntervalFromScaled (42602354013449/5000000000000:ℚ) (20004186910141,20004186910144)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3573736670103/5000000000000:ℚ), (3625322389653/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (109/128:ℚ) (7147473340206,7147473340209)) (right:=powerIntervalFromScaled (439/512:ℚ) (7250644779303,7250644779306)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(9563649414001/5000000000000:ℚ), (9595943756081/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13638371262369/10000000000000:ℚ) (19127298828002,19127298828005)) (right:=powerIntervalFromScaled (6830193597433/5000000000000:ℚ) (19191887512159,19191887512162)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(3724215940551/10000000000000:ℚ), (947682791557/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-19/128:ℚ), (-73/512:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (19/128 : ℝ)
  have h46 : (⟨(19/128:ℚ), (19/128:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19/128:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(92788935789/5000000000000:ℚ), (185577871581/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19/128:ℚ) (185577871578,185577871581)) (right:=powerIntervalFromScaled (19/128:ℚ) (185577871578,185577871581)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-185577871581/10000000000000:ℚ), (-92788935789/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-19/128 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-185577871581/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (73/512 : ℝ)
  have h58 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73/512:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(42649168443/2500000000000:ℚ), (6823866951/400000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (170596673772,170596673775)) (right:=powerIntervalFromScaled (73/512:ℚ) (170596673772,170596673775)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-6823866951/400000000000:ℚ), (-42649168443/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-73/512 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-42649168443/2500000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-19/128 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-73/512 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-185577871581/10000000000000:ℚ), (-42649168443/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-185577871581/5000000000000:ℚ), (-42649168443/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(42591257495949/10000000000000:ℚ), (21296718634367/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10001848538059/5000000000000:ℚ) (42591257495949,42591257495952)) (right:=powerIntervalFromScaled (312565420471/156250000000:ℚ) (42593437268731,42593437268734)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-17428729039/2000000000000:ℚ), (-80104675607/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(2324953527367/5000000000000:ℚ), (2366477652453/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-4898692871/500000000000:ℚ), (-90060084691/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(189598685577/400000000000:ℚ), (2415464581163/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(-3305295623/2000000000000:ℚ), (18608886197/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound7 (t : ℝ) (htI : (⟨(875/1024:ℚ), (875/1024:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(605753897/10000000000000:ℚ), (151438477/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(149/1024:ℚ), (149/1024:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(149/1024:ℚ), (149/1024:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6151457358063/10000000000000:ℚ), (3075728679033/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (875/1024:ℚ) (6151457358063,6151457358066)) (right:=powerIntervalFromScaled (875/1024:ℚ) (6151457358063,6151457358066)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26151457358063/10000000000000:ℚ), (13075728679033/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(426542158311/312500000000:ℚ), (2729869813191/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26151457358063/10000000000000:ℚ) (13649349065952,13649349065955)) (right:=powerIntervalFromScaled (13075728679033/5000000000000:ℚ) (13649349065952,13649349065955)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(5180225901/2000000000000:ℚ), (6475282377/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (149/1024:ℚ) (25901129505,25901129508)) (right:=powerIntervalFromScaled (149/1024:ℚ) (25901129505,25901129508)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(5180225901/1000000000000:ℚ), (6475282377/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85201416855277/10000000000000:ℚ), (42600708427643/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001968421959/5000000000000:ℚ), (20003936843921/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85201416855277/10000000000000:ℚ) (20003936843918,20003936843921)) (right:=powerIntervalFromScaled (42600708427643/5000000000000:ℚ) (20003936843918,20003936843921)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(3408406253957/2000000000000:ℚ), (17042031269789/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(70281331609/31250000000:ℚ), (5622506528721/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5447994845099/10000000000000:ℚ), (-5447994845091/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(1173/1024:ℚ), (1173/1024:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(1634580179699/1000000000000:ℚ), (3269160359399/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1362150149749/2500000000000:ℚ), (5448600598999/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(605753897/10000000000000:ℚ), (151438477/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip7 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (109/128 : ℝ)≤t) (hhi : t≤(439/512 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (109/128 : ℝ) (439/512 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound7 (875/1024 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (605753897/10000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (875/1024 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(109/128 : ℝ)) hi
    (L:=(18608886197/2500000000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound7 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-3305295623/2000000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(18608886197/2500000000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((109/128 : ℝ)+(439/512 : ℝ))/2=(875/1024 : ℝ) by norm_num]
    linarith only [value]

private theorem cyclicSlopeBound8 (t : ℝ) (htI : (⟨(439/512:ℚ), (221/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(337661689/125000000000:ℚ), (29555990701/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(35/256:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(35/256:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6216861441629/10000000000000:ℚ), (126981551331/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (6216861441629,6216861441632)) (right:=powerIntervalFromScaled (221/256:ℚ) (6349077566547,6349077566550)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26216861441629/10000000000000:ℚ), (526981551331/200000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6830193597431/5000000000000:ℚ), (2736528863319/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26216861441629/10000000000000:ℚ) (13660387194862,13660387194865)) (right:=powerIntervalFromScaled (526981551331/200000000000:ℚ) (13682644316592,13682644316595)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2136528863/1000000000000:ℚ), (24323353879/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (21365288630,21365288633)) (right:=powerIntervalFromScaled (73/512:ℚ) (24323353876,24323353879)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2136528863/500000000000:ℚ), (24323353879/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85192345173527/10000000000000:ℚ), (21299565326007/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4000649507087/2000000000000:ℚ), (10001848538061/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85192345173527/10000000000000:ℚ) (20003247535435,20003247535438)) (right:=powerIntervalFromScaled (21299565326007/2500000000000:ℚ) (20003697076119,20003697076122)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(7250644779303/10000000000000:ℚ), (7354587588401/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (7250644779303,7250644779306)) (right:=powerIntervalFromScaled (221/256:ℚ) (7354587588398,7354587588401)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(4797971878037/2500000000000:ℚ), (9628649607811/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6830193597431/5000000000000:ℚ) (19191887512148,19191887512151)) (right:=powerIntervalFromScaled (2736528863319/2000000000000:ℚ) (19257299215619,19257299215622)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(753028210043/2000000000000:ℚ), (119754173211/312500000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-73/512:ℚ), (-35/256:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (73/512 : ℝ)
  have h46 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (73/512:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(42649168443/2500000000000:ℚ), (6823866951/400000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (170596673772,170596673775)) (right:=powerIntervalFromScaled (73/512:ℚ) (170596673772,170596673775)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-6823866951/400000000000:ℚ), (-42649168443/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-73/512 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-6823866951/400000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (35/256 : ℝ)
  have h58 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35/256:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(31254365083/2000000000000:ℚ), (78135912709/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (156271825415,156271825418)) (right:=powerIntervalFromScaled (35/256:ℚ) (156271825415,156271825418)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-78135912709/5000000000000:ℚ), (-31254365083/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-35/256 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-31254365083/2000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-73/512 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-35/256 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-6823866951/400000000000:ℚ), (-31254365083/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-6823866951/200000000000:ℚ), (-31254365083/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(42589257080677/10000000000000:ℚ), (4259125749597/1000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4000649507087/2000000000000:ℚ) (42589257080677,42589257080680)) (right:=powerIntervalFromScaled (10001848538061/5000000000000:ℚ) (42591257495967,42591257495970)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-40056268991/5000000000000:ℚ), (-7338211389/1000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(587625563707/1250000000000:ℚ), (4784648656139/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-90068924203/10000000000000:ℚ), (-20625510751/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(239175327633/500000000000:ℚ), (2437358790171/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(337661689/125000000000:ℚ), (29555990701/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound8 (t : ℝ) (htI : (⟨(439/512:ℚ), (439/512:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(361023187/5000000000000:ℚ), (180511597/2500000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(73/512:ℚ), (73/512:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6216861441629/10000000000000:ℚ), (194276920051/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (439/512:ℚ) (6216861441629,6216861441632)) (right:=powerIntervalFromScaled (439/512:ℚ) (6216861441629,6216861441632)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26216861441629/10000000000000:ℚ), (819276920051/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6830193597431/5000000000000:ℚ), (6830193597433/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26216861441629/10000000000000:ℚ) (13660387194862,13660387194865)) (right:=powerIntervalFromScaled (819276920051/312500000000:ℚ) (13660387194863,13660387194866)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(6080838469/2500000000000:ℚ), (24323353879/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (73/512:ℚ) (24323353876,24323353879)) (right:=powerIntervalFromScaled (73/512:ℚ) (24323353876,24323353879)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(6080838469/1250000000000:ℚ), (24323353879/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85198261304019/10000000000000:ℚ), (21299565326007/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001848538059/5000000000000:ℚ), (10001848538061/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85198261304019/10000000000000:ℚ) (20003697076118,20003697076121)) (right:=powerIntervalFromScaled (21299565326007/2500000000000:ℚ) (20003697076119,20003697076122)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1065988314751/625000000000:ℚ), (8527906518011/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22489756548737/10000000000000:ℚ), (22489756548743/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-5433943512727/10000000000000:ℚ), (-1086788702543/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(585/512:ℚ), (585/512:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(3260799335461/2000000000000:ℚ), (16303996677309/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5434665559101/10000000000000:ℚ), (5434665559103/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(361023187/5000000000000:ℚ), (180511597/2500000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip8 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (439/512 : ℝ)≤t) (hhi : t≤(221/256 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (439/512 : ℝ) (221/256 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound8 (439/512 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (361023187/5000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (439/512 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(439/512 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound8 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (337661689/125000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound9 (t : ℝ) (htI : (⟨(221/256:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(9507160667/2000000000000:ℚ), (7209413791/312500000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6349077566547/10000000000000:ℚ), (3309595277401/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (6349077566547,6349077566550)) (right:=powerIntervalFromScaled (7/8:ℚ) (6619190554799,6619190554802)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26349077566547/10000000000000:ℚ), (13309595277401/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(855165269787/625000000000:ℚ), (6863940561951/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26349077566547/10000000000000:ℚ) (13682644316592,13682644316595)) (right:=powerIntervalFromScaled (13309595277401/5000000000000:ℚ) (13727881123899,13727881123902)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(8098823689/5000000000000:ℚ), (21365288633/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (16197647378,16197647381)) (right:=powerIntervalFromScaled (35/256:ℚ) (21365288630,21365288633)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(8098823689/2500000000000:ℚ), (21365288633/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85182009891023/10000000000000:ℚ), (2662260786673/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001231076099/5000000000000:ℚ), (20003247535439/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85182009891023/10000000000000:ℚ) (20002462152198,20002462152201)) (right:=powerIntervalFromScaled (2662260786673/312500000000:ℚ) (20003247535436,20003247535439)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3677293794199/5000000000000:ℚ), (472799325343/625000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (7354587588398,7354587588401)) (right:=powerIntervalFromScaled (7/8:ℚ) (7564789205485,7564789205488)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(1925729921561/1000000000000:ℚ), (19390603921/10000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (855165269787/625000000000:ℚ) (19257299215610,19257299215613)) (right:=powerIntervalFromScaled (6863940561951/5000000000000:ℚ) (19390603920997,19390603921000)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(1896430770893/5000000000000:ℚ), (1964135552133/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-35/256:ℚ), (-1/8:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (35/256 : ℝ)
  have h46 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (35/256:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(31254365083/2000000000000:ℚ), (78135912709/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (156271825415,156271825418)) (right:=powerIntervalFromScaled (35/256:ℚ) (156271825415,156271825418)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-78135912709/5000000000000:ℚ), (-31254365083/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-35/256 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-78135912709/5000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/8 : ℝ)
  have h58 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(16197647379/1250000000000:ℚ), (25916235807/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (129581179032,129581179035)) (right:=powerIntervalFromScaled (1/8:ℚ) (129581179032,129581179035)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-25916235807/2000000000000:ℚ), (-16197647379/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/8 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-16197647379/1250000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-35/256 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/8 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-78135912709/5000000000000:ℚ), (-16197647379/1250000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-78135912709/2500000000000:ℚ), (-16197647379/625000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(10646440578521/2500000000000:ℚ), (21294628540349/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10001231076099/5000000000000:ℚ) (42585762314084,42585762314087)) (right:=powerIntervalFromScaled (20003247535439/10000000000000:ℚ) (42589257080695,42589257080698)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-36695791487/5000000000000:ℚ), (-7606447489/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(1183903801653/2500000000000:ℚ), (4904682169943/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-82512688907/10000000000000:ℚ), (-68414214263/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(38432235367/80000000000:ℚ), (99743897177/200000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(9507160667/2000000000000:ℚ), (7209413791/312500000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound9 (t : ℝ) (htI : (⟨(221/256:ℚ), (221/256:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(1146728091/10000000000000:ℚ), (1146728103/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(35/256:ℚ), (35/256:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6349077566547/10000000000000:ℚ), (126981551331/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (221/256:ℚ) (6349077566547,6349077566550)) (right:=powerIntervalFromScaled (221/256:ℚ) (6349077566547,6349077566550)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26349077566547/10000000000000:ℚ), (526981551331/200000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(855165269787/625000000000:ℚ), (2736528863319/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26349077566547/10000000000000:ℚ) (13682644316592,13682644316595)) (right:=powerIntervalFromScaled (526981551331/200000000000:ℚ) (13682644316592,13682644316595)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2136528863/1000000000000:ℚ), (21365288633/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (35/256:ℚ) (21365288630,21365288633)) (right:=powerIntervalFromScaled (35/256:ℚ) (21365288630,21365288633)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2136528863/500000000000:ℚ), (21365288633/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85192345173527/10000000000000:ℚ), (2662260786673/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(4000649507087/2000000000000:ℚ), (20003247535439/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85192345173527/10000000000000:ℚ) (20003247535435,20003247535438)) (right:=powerIntervalFromScaled (2662260786673/312500000000:ℚ) (20003247535436,20003247535439)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(4270900596981/2500000000000:ℚ), (2135450298491/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11244625569569/5000000000000:ℚ), (2811156392393/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-270282437561/500000000000:ℚ), (-540564875121/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(291/256:ℚ), (291/256:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(8110193218967/5000000000000:ℚ), (16220386437939/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5406795479311/10000000000000:ℚ), (5406795479313/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(1146728091/10000000000000:ℚ), (1146728103/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip9 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (221/256 : ℝ)≤t) (hhi : t≤(7/8 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (221/256 : ℝ) (7/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound9 (221/256 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (1146728091/10000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (221/256 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(221/256 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound9 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (9507160667/2000000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound10 (t : ℝ) (htI : (⟨(7/8:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(884529469/5000000000000:ℚ), (744225870023/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6619190554799/10000000000000:ℚ), (7777438692479/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6619190554799,6619190554802)) (right:=powerIntervalFromScaled (59/64:ℚ) (7777438692476,7777438692479)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26619190554799/10000000000000:ℚ), (27777438692479/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6863940561949/5000000000000:ℚ), (6959206321627/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26619190554799/10000000000000:ℚ) (13727881123898,13727881123901)) (right:=powerIntervalFromScaled (27777438692479/10000000000000:ℚ) (13918412643251,13918412643254)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1895357761/5000000000000:ℚ), (16197647381/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (3790715522,3790715525)) (right:=powerIntervalFromScaled (1/8:ℚ) (16197647378,16197647381)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1895357761/2500000000000:ℚ), (16197647381/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85157196027311/10000000000000:ℚ), (10647751236379/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000288135617/5000000000000:ℚ), (10001231076101/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85157196027311/10000000000000:ℚ) (20000576271234,20000576271237)) (right:=powerIntervalFromScaled (10647751236379/1250000000000:ℚ) (20002462152199,20002462152202)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1512957841097/2000000000000:ℚ), (4218271833209/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (7564789205485,7564789205488)) (right:=powerIntervalFromScaled (59/64:ℚ) (8436543666415,8436543666418)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(3878120784197/2000000000000:ℚ), (19957332351367/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6863940561949/5000000000000:ℚ) (19390603920985,19390603920988)) (right:=powerIntervalFromScaled (6959206321627/5000000000000:ℚ) (19957332351364,19957332351367)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(473810143579/1250000000000:ℚ), (271927569301/625000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/8:ℚ), (-5/64:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/8 : ℝ)
  have h46 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(16197647379/1250000000000:ℚ), (25916235807/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (129581179032,129581179035)) (right:=powerIntervalFromScaled (1/8:ℚ) (129581179032,129581179035)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-25916235807/2000000000000:ℚ), (-16197647379/1250000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/8 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-25916235807/2000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (5/64 : ℝ)
  have h58 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(24260579351/5000000000000:ℚ), (9704231741/2000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (48521158702,48521158705)) (right:=powerIntervalFromScaled (5/64:ℚ) (48521158702,48521158705)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-9704231741/2000000000000:ℚ), (-24260579351/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-5/64 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-24260579351/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-1/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-5/64 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-25916235807/2000000000000:ℚ), (-24260579351/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-25916235807/1000000000000:ℚ), (-24260579351/2500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(21288685603967/5000000000000:ℚ), (8517152462821/2000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10000288135617/5000000000000:ℚ) (42577371207934,42577371207937)) (right:=powerIntervalFromScaled (10001231076101/5000000000000:ℚ) (42585762314102,42585762314105)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-15217141801/2500000000000:ℚ), (-22787502707/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(946528628587/2000000000000:ℚ), (679035771853/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-68433312737/10000000000000:ℚ), (-25619533543/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(2379131338239/5000000000000:ℚ), (5500719487561/10000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(884529469/5000000000000:ℚ), (744225870023/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound10 (t : ℝ) (htI : (⟨(7/8:ℚ), (7/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(2770427307/10000000000000:ℚ), (69260683/250000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/8:ℚ), (1/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(6619190554799/10000000000000:ℚ), (3309595277401/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/8:ℚ) (6619190554799,6619190554802)) (right:=powerIntervalFromScaled (7/8:ℚ) (6619190554799,6619190554802)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(26619190554799/10000000000000:ℚ), (13309595277401/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(6863940561949/5000000000000:ℚ), (6863940561951/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26619190554799/10000000000000:ℚ) (13727881123898,13727881123901)) (right:=powerIntervalFromScaled (13309595277401/5000000000000:ℚ) (13727881123899,13727881123902)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(8098823689/5000000000000:ℚ), (16197647381/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/8:ℚ) (16197647378,16197647381)) (right:=powerIntervalFromScaled (1/8:ℚ) (16197647378,16197647381)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(8098823689/2500000000000:ℚ), (16197647381/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85182009891023/10000000000000:ℚ), (10647751236379/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10001231076099/5000000000000:ℚ), (10001231076101/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85182009891023/10000000000000:ℚ) (20002462152198,20002462152201)) (right:=powerIntervalFromScaled (10647751236379/1250000000000:ℚ) (20002462152199,20002462152202)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(8570041628027/5000000000000:ℚ), (857004162803/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22488368148473/10000000000000:ℚ), (11244184074239/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-668535611553/1250000000000:ℚ), (-5348284892413/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(9/8:ℚ), (9/8:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(16053165959193/10000000000000:ℚ), (16053165959197/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(5351055319731/10000000000000:ℚ), (5351055319733/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(2770427307/10000000000000:ℚ), (69260683/250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip10 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (7/8 : ℝ)≤t) (hhi : t≤(59/64 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (7/8 : ℝ) (59/64 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound10 (7/8 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (2770427307/10000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (7/8 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(7/8 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound10 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (884529469/5000000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound11 (t : ℝ) (htI : (⟨(59/64:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(365939804029/10000000000000:ℚ), (1123627061797/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1944359673119/2500000000000:ℚ), (2266387726453/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (7777438692476,7777438692479)) (right:=powerIntervalFromScaled (31/32:ℚ) (9065550905809,9065550905812)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6944359673119/2500000000000:ℚ), (7266387726453/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13918412643251/10000000000000:ℚ), (14124097233679/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6944359673119/2500000000000:ℚ) (13918412643251,13918412643254)) (right:=powerIntervalFromScaled (7266387726453/2500000000000:ℚ) (14124097233676,14124097233679)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(223401747/10000000000000:ℚ), (151628621/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (223401747,223401750)) (right:=powerIntervalFromScaled (5/64:ℚ) (3790715522,3790715525)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(223401747/5000000000000:ℚ), (151628621/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85150061399761/10000000000000:ℚ), (2128929900683/250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000033962887/10000000000000:ℚ), (20000576271237/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85150061399761/10000000000000:ℚ) (20000033962887,20000033962890)) (right:=powerIntervalFromScaled (2128929900683/250000000000:ℚ) (20000576271234,20000576271237)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1687308733283/2000000000000:ℚ), (4678994015903/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (8436543666415,8436543666418)) (right:=powerIntervalFromScaled (31/32:ℚ) (9357988031803,9357988031806)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(3991466470271/2000000000000:ℚ), (2057869641149/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13918412643251/10000000000000:ℚ) (19957332351355,19957332351358)) (right:=powerIntervalFromScaled (14124097233679/10000000000000:ℚ) (20578696411487,20578696411490)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4099649218647/10000000000000:ℚ), (1172249360167/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-5/64:ℚ), (-1/32:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/64 : ℝ)
  have h46 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/64:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(24260579351/5000000000000:ℚ), (9704231741/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (48521158702,48521158705)) (right:=powerIntervalFromScaled (5/64:ℚ) (48521158702,48521158705)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-9704231741/2000000000000:ℚ), (-24260579351/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-5/64 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-9704231741/2000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/32 : ℝ)
  have h58 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(55850437/78125000000:ℚ), (7148855939/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (7148855936,7148855939)) (right:=powerIntervalFromScaled (1/32:ℚ) (7148855936,7148855939)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 - v60
  have h62 : (⟨(-7148855939/10000000000000:ℚ), (-55850437/78125000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h60) (by decide +kernel) (by decide +kernel)
  have h62SignedHi : signedNormPower p (-1/32 : ℝ)=v62 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v62,v60,v36,v58,v2,v50]
  have h62Hi : v62≤(-55850437/78125000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h62.2
  have h44Lo : (-5/64 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(-1/32 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v70 : ℝ := signedNormPower p v44
  have h70 : (⟨(-9704231741/2000000000000:ℚ), (-55850437/78125000000:ℚ)⟩ : RatInterval).Contains v70 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h62SignedHi.trans_le h62Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v70,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v72 : ℝ := v4 * v70
  have h72 : (⟨(-9704231741/1000000000000:ℚ), (-55850437/39062500000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h70) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v28 ^ v36
  have h74 : (⟨(8514991680289/2000000000000:ℚ), (851547424159/200000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20000033962887/10000000000000:ℚ) (42574958401445,42574958401448)) (right:=powerIntervalFromScaled (20000576271237/10000000000000:ℚ) (42577371207947,42577371207950)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 / v74
  have h76 : (⟨(-4558657063/2000000000000:ℚ), (-671610833/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h72 h74 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v34 * v42
  have h78 : (⟨(5118658028433/10000000000000:ℚ), (5854494644521/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v0 * v76
  have h80 : (⟨(-12813017407/5000000000000:ℚ), (-235962071/625000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h76) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(5122433421569/10000000000000:ℚ), (1176024135867/2000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 / v6
  have h84 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v82 - v84
  have h86 : (⟨(365939804029/10000000000000:ℚ), (1123627061797/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h82 h84) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v62,v70,v72,v74,v76,v78,v80,v82,v84,v86,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h86

private theorem cyclicDeficitBound11 (t : ℝ) (htI : (⟨(59/64:ℚ), (59/64:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(9910040519/5000000000000:ℚ), (396401621/200000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/64:ℚ), (5/64:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(1944359673119/2500000000000:ℚ), (7777438692479/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59/64:ℚ) (7777438692476,7777438692479)) (right:=powerIntervalFromScaled (59/64:ℚ) (7777438692476,7777438692479)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(6944359673119/2500000000000:ℚ), (27777438692479/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(13918412643251/10000000000000:ℚ), (6959206321627/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6944359673119/2500000000000:ℚ) (13918412643251,13918412643254)) (right:=powerIntervalFromScaled (27777438692479/10000000000000:ℚ) (13918412643251,13918412643254)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1895357761/5000000000000:ℚ), (151628621/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/64:ℚ) (3790715522,3790715525)) (right:=powerIntervalFromScaled (5/64:ℚ) (3790715522,3790715525)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1895357761/2500000000000:ℚ), (151628621/200000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85157196027311/10000000000000:ℚ), (2128929900683/250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10000288135617/5000000000000:ℚ), (20000576271237/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85157196027311/10000000000000:ℚ) (20000576271234,20000576271237)) (right:=powerIntervalFromScaled (2128929900683/250000000000:ℚ) (20000576271234,20000576271237)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(17377973289857/10000000000000:ℚ), (8688986644931/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11243123945111/5000000000000:ℚ), (22486247890227/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-510827460037/1000000000000:ℚ), (-127706865009/250000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(69/64:ℚ), (69/64:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(7692142022113/5000000000000:ℚ), (1538428404423/1000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(80126479397/156250000000:ℚ), (512809468141/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(9910040519/5000000000000:ℚ), (396401621/200000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip11 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (59/64 : ℝ)≤t) (hhi : t≤(31/32 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (59/64 : ℝ) (31/32 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound11 (59/64 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (9910040519/5000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (59/64 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(59/64 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound11 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (365939804029/10000000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound12 (t : ℝ) (htI : (⟨(31/32:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(67597535937/1250000000000:ℚ), (426821374263/2000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(0:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9065550905809/10000000000000:ℚ), (1507531632367/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9065550905809,9065550905812)) (right:=powerIntervalFromScaled (17/16:ℚ) (12060253058933,12060253058936)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(29065550905809/10000000000000:ℚ), (4007531632367/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(564963889347/400000000000:ℚ), (14579524103667/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29065550905809/10000000000000:ℚ) (14124097233675,14124097233678)) (right:=powerIntervalFromScaled (4007531632367/1250000000000:ℚ) (14579524103664,14579524103667)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(0:ℚ), (475564319/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1/16:ℚ) (1902257273,1902257276)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(0:ℚ), (475564319/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85149614596267/10000000000000:ℚ), (42576709555411/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(9999999999999/5000000000000:ℚ), (20000289188833/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85149614596267/10000000000000:ℚ) (19999999999998,20000000000001)) (right:=powerIntervalFromScaled (42576709555411/5000000000000:ℚ) (20000289188830,20000289188833)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(9357988031803/10000000000000:ℚ), (11350826408411/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9357988031803,9357988031806)) (right:=powerIntervalFromScaled (17/16:ℚ) (11350826408408,11350826408411)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(823147856459/400000000000:ℚ), (21989917387551/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (564963889347/400000000000:ℚ) (20578696411475,20578696411478)) (right:=powerIntervalFromScaled (14579524103667/10000000000000:ℚ) (21989917387548,21989917387551)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(851116251769/2000000000000:ℚ), (5515814112541/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(-1/32:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/32 : ℝ)
  have h46 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/32:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(55850437/78125000000:ℚ), (7148855939/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (7148855936,7148855939)) (right:=powerIntervalFromScaled (1/32:ℚ) (7148855936,7148855939)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v52 : ℝ := v50 - v48
  have h52 : (⟨(-7148855939/10000000000000:ℚ), (-55850437/78125000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h50 h48) (by decide +kernel) (by decide +kernel)
  have h52SignedLo : signedNormPower p (-1/32 : ℝ)=v52 := by
    rw [signedNormPower_of_nonpos hp (by norm_num)] <;>
      norm_num [v52,v48,v36,v46,v2,v50]
  have h52Lo : (-7148855939/10000000000000 : ℝ)≤v52 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h52.1
  let v58 : ℝ := (1/16 : ℝ)
  have h58 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v58 := by simpa [v58,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v60 : ℝ := v58 ^ v36
  have h60 : (⟨(30436116391/10000000000000:ℚ), (15218058197/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (30436116391,30436116394)) (right:=powerIntervalFromScaled (1/16:ℚ) (30436116391,30436116394)) h58 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h60SignedHi : signedNormPower p (1/16 : ℝ)=v60 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v60,v36,v58,v2,v50]
  have h60Hi : v60≤(15218058197/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h60.2
  have h44Lo : (-1/32 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v68 : ℝ := signedNormPower p v44
  have h68 : (⟨(-7148855939/10000000000000:ℚ), (15218058197/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := by
    have hl := h52Lo.trans_eq h52SignedLo.symm
    have hu := h60SignedHi.trans_le h60Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v68,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v70 : ℝ := v4 * v68
  have h70 : (⟨(-7148855939/5000000000000:ℚ), (15218058197/2500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v28 ^ v36
  have h72 : (⟨(10643701824531/2500000000000:ℚ), (21288046964437/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9999999999999/5000000000000:ℚ) (42574807298124,42574807298127)) (right:=powerIntervalFromScaled (20000289188833/10000000000000:ℚ) (42576093928871,42576093928874)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-3358256393/10000000000000:ℚ), (22876339/16000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v34 * v42
  have h76 : (⟨(5313348536543/10000000000000:ℚ), (1377364973671/2000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v0 * v74
  have h78 : (⟨(-1887810249/5000000000000:ℚ), (16074631507/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h74) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(1324318476259/2500000000000:ℚ), (6890600488853/10000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v30 / v6
  have h82 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v80 - v82
  have h84 : (⟨(67597535937/1250000000000:ℚ), (426821374263/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h80 h82) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v58,v60,v68,v70,v72,v74,v76,v78,v80,v82,v84,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h84

private theorem cyclicDeficitBound12 (t : ℝ) (htI : (⟨(31/32:ℚ), (31/32:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(54278701363/10000000000000:ℚ), (54278701377/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/32:ℚ), (1/32:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(9065550905809/10000000000000:ℚ), (2266387726453/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31/32:ℚ) (9065550905809,9065550905812)) (right:=powerIntervalFromScaled (31/32:ℚ) (9065550905809,9065550905812)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(29065550905809/10000000000000:ℚ), (7266387726453/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(564963889347/400000000000:ℚ), (14124097233679/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29065550905809/10000000000000:ℚ) (14124097233675,14124097233678)) (right:=powerIntervalFromScaled (7266387726453/2500000000000:ℚ) (14124097233676,14124097233679)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(223401747/10000000000000:ℚ), (893607/40000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/32:ℚ) (223401747,223401750)) (right:=powerIntervalFromScaled (1/32:ℚ) (223401747,223401750)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(223401747/5000000000000:ℚ), (893607/20000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85150061399761/10000000000000:ℚ), (8515006139977/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20000033962887/10000000000000:ℚ), (20000033962891/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85150061399761/10000000000000:ℚ) (20000033962887,20000033962890)) (right:=powerIntervalFromScaled (8515006139977/1000000000000:ℚ) (20000033962888,20000033962891)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(17634782842077/10000000000000:ℚ), (17634782842083/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(11242819091897/5000000000000:ℚ), (112428190919/50000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-4850855341723/10000000000000:ℚ), (-4850855341711/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(33/32:ℚ), (33/32:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(735770106463/500000000000:ℚ), (919712633079/625000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2452567021543/5000000000000:ℚ), (306570877693/625000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(54278701363/10000000000000:ℚ), (54278701377/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip12 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (31/32 : ℝ)≤t) (hhi : t≤(17/16 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (31/32 : ℝ) (17/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound12 (31/32 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (54278701363/10000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (31/32 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(31/32 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound12 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (67597535937/1250000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound13 (t : ℝ) (htI : (⟨(17/16:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(127001767493/2500000000000:ℚ), (171164670101/400000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(12060253058933/10000000000000:ℚ), (1245466233203/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (12060253058933,12060253058936)) (right:=powerIntervalFromScaled (5/4:ℚ) (19927459731245,19927459731248)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(32060253058933/10000000000000:ℚ), (2495466233203/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(911220256479/625000000000:ℚ), (15652593414143/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32060253058933/10000000000000:ℚ) (14579524103664,14579524103667)) (right:=powerIntervalFromScaled (2495466233203/625000000000:ℚ) (15652593414140,15652593414143)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1902257273/10000000000000:ℚ), (34480585793/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (1902257273,1902257276)) (right:=powerIntervalFromScaled (1/4:ℚ) (137922343169,137922343172)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1902257273/5000000000000:ℚ), (34480585793/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85153419110813/10000000000000:ℚ), (42712729641307/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2000028918883/1000000000000:ℚ), (4004188979623/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85153419110813/10000000000000:ℚ) (20000289188830,20000289188833)) (right:=powerIntervalFromScaled (42712729641307/5000000000000:ℚ) (20020944898112,20020944898115)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(1418853301051/1250000000000:ℚ), (15941967784999/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (11350826408408,11350826408411)) (right:=powerIntervalFromScaled (5/4:ℚ) (15941967784996,15941967784999)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(21989917387539/10000000000000:ℚ), (40813642749/16000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (911220256479/625000000000:ℚ) (21989917387539,21989917387542)) (right:=powerIntervalFromScaled (15652593414143/10000000000000:ℚ) (25508526718122,25508526718125)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(4449816539323/10000000000000:ℚ), (7249671521747/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/16:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/16 : ℝ)
  have h46 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/16:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(30436116391/10000000000000:ℚ), (15218058197/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (30436116391,30436116394)) (right:=powerIntervalFromScaled (1/16:ℚ) (30436116391,30436116394)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/16 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (30436116391/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (1/4 : ℝ)
  have h56 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(13792234317/250000000000:ℚ), (551689372683/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (551689372680,551689372683)) (right:=powerIntervalFromScaled (1/4:ℚ) (551689372680,551689372683)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (1/4 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(551689372683/10000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/16 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1/4 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(30436116391/10000000000000:ℚ), (551689372683/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(30436116391/5000000000000:ℚ), (551689372683/5000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(42576093928857/10000000000000:ℚ), (4266804574777/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2000028918883/1000000000000:ℚ) (42576093928857,42576093928860)) (right:=powerIntervalFromScaled (4004188979623/2000000000000:ℚ) (42668045747767,42668045747770)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(7133234217/5000000000000:ℚ), (32394315787/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(5555862938337/10000000000000:ℚ), (9051649875193/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(1603950513/1000000000000:ℚ), (11654490033/400000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(658062585939/1250000000000:ℚ), (9035610370063/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(127001767493/2500000000000:ℚ), (171164670101/400000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound13 (t : ℝ) (htI : (⟨(17/16:ℚ), (17/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(17669825209/1000000000000:ℚ), (88349126051/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/16:ℚ), (-1/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/16:ℚ), (1/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(12060253058933/10000000000000:ℚ), (1507531632367/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/16:ℚ) (12060253058933,12060253058936)) (right:=powerIntervalFromScaled (17/16:ℚ) (12060253058933,12060253058936)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(32060253058933/10000000000000:ℚ), (4007531632367/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(911220256479/625000000000:ℚ), (14579524103667/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32060253058933/10000000000000:ℚ) (14579524103664,14579524103667)) (right:=powerIntervalFromScaled (4007531632367/1250000000000:ℚ) (14579524103664,14579524103667)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(1902257273/10000000000000:ℚ), (475564319/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/16:ℚ) (1902257273,1902257276)) (right:=powerIntervalFromScaled (1/16:ℚ) (1902257273,1902257276)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(1902257273/5000000000000:ℚ), (475564319/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(85153419110813/10000000000000:ℚ), (42576709555411/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2000028918883/1000000000000:ℚ), (20000289188833/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85153419110813/10000000000000:ℚ) (20000289188830,20000289188833)) (right:=powerIntervalFromScaled (42576709555411/5000000000000:ℚ) (20000289188830,20000289188833)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(1820341061487/1000000000000:ℚ), (145627284919/80000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22485925129217/10000000000000:ℚ), (11242962564611/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-267657157147/625000000000:ℚ), (-2141257257171/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(15/16:ℚ), (15/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(13377638299327/10000000000000:ℚ), (13377638299331/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(2229606383221/5000000000000:ℚ), (1114803191611/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(17669825209/1000000000000:ℚ), (88349126051/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip13 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (17/16 : ℝ)≤t) (hhi : t≤(5/4 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (17/16 : ℝ) (5/4 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound13 (17/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (17669825209/1000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (17/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(17/16 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound13 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (127001767493/2500000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicSlopeBound14 (t : ℝ) (htI : (⟨(5/4:ℚ), (23/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(236733391877/2500000000000:ℚ), (2702937972827/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-7/16:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3985491946249/2000000000000:ℚ), (30690804084317/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (19927459731245,19927459731248)) (right:=powerIntervalFromScaled (23/16:ℚ) (30690804084314,30690804084317)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(7985491946249/2000000000000:ℚ), (50690804084317/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(782629670707/500000000000:ℚ), (4227391107163/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7985491946249/2000000000000:ℚ) (15652593414140,15652593414143)) (right:=powerIntervalFromScaled (50690804084317/10000000000000:ℚ) (16909564428649,16909564428652)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(137922343169/10000000000000:ℚ), (388680006727/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (137922343169,137922343172)) (right:=powerIntervalFromScaled (7/16:ℚ) (777360013451,777360013454)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(137922343169/5000000000000:ℚ), (388680006727/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(17085091856521/2000000000000:ℚ), (43352167311589/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20020944898111/10000000000000:ℚ), (20117456809013/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17085091856521/2000000000000:ℚ) (20020944898111,20020944898114)) (right:=powerIntervalFromScaled (43352167311589/5000000000000:ℚ) (20117456809010,20117456809013)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(3985491946249/2500000000000:ℚ), (4270024916079/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (15941967784996,15941967784999)) (right:=powerIntervalFromScaled (23/16:ℚ) (21350124580392,21350124580395)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(797141459941/312500000000:ℚ), (14988796517563/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (782629670707/500000000000:ℚ) (25508526718112,25508526718115)) (right:=powerIntervalFromScaled (4227391107163/2500000000000:ℚ) (29977593035123,29977593035126)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(5317961240689/10000000000000:ℚ), (8369799171991/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(1/4:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (1/4 : ℝ)
  have h46 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1/4:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(13792234317/250000000000:ℚ), (551689372683/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (551689372680,551689372683)) (right:=powerIntervalFromScaled (1/4:ℚ) (551689372680,551689372683)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (1/4 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (13792234317/250000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := (7/16 : ℝ)
  have h56 : (⟨(7/16:ℚ), (7/16:ℚ)⟩ : RatInterval).Contains v56 := by simpa [v56,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7/16:ℚ)
  let v58 : ℝ := v56 ^ v36
  have h58 : (⟨(1776822887889/10000000000000:ℚ), (444205721973/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (1776822887889,1776822887892)) (right:=powerIntervalFromScaled (7/16:ℚ) (1776822887889,1776822887892)) h56 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58SignedHi : signedNormPower p (7/16 : ℝ)=v58 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v58,v36,v56,v2,v50]
  have h58Hi : v58≤(444205721973/2500000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.2
  have h44Lo : (1/4 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(7/16 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v66 : ℝ := signedNormPower p v44
  have h66 : (⟨(13792234317/250000000000:ℚ), (444205721973/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h58SignedHi.trans_le h58Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v66,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v68 : ℝ := v4 * v66
  have h68 : (⟨(13792234317/125000000000:ℚ), (444205721973/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v28 ^ v36
  have h70 : (⟨(170672182991/40000000000:ℚ), (43099053447129/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20020944898111/10000000000000:ℚ) (42668045747750,42668045747753)) (right:=powerIntervalFromScaled (20117456809013/10000000000000:ℚ) (43099053447126,43099053447129)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v68 / v70
  have h72 : (⟨(256009971707/10000000000000:ℚ), (41642940443/500000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h70 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v34 * v42
  have h74 : (⟨(3319896843337/5000000000000:ℚ), (5225098227091/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v0 * v72
  have h76 : (⟨(28782689099/1000000000000:ℚ), (468183250813/5000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h72) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v74 - v76
  have h78 : (⟨(712928398131/1250000000000:ℚ), (1270296195399/1250000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h74 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v30 / v6
  have h80 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := v78 - v80
  have h82 : (⟨(236733391877/2500000000000:ℚ), (2702937972827/5000000000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h78 h80) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v58,v66,v68,v70,v72,v74,v76,v78,v80,v82,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h82

private theorem cyclicDeficitBound14 (t : ℝ) (htI : (⟨(5/4:ℚ), (5/4:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(601424316259/10000000000000:ℚ), (60142431627/1000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1/4:ℚ), (-1/4:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(1/4:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(3985491946249/2000000000000:ℚ), (1245466233203/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/4:ℚ) (19927459731245,19927459731248)) (right:=powerIntervalFromScaled (5/4:ℚ) (19927459731245,19927459731248)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(7985491946249/2000000000000:ℚ), (2495466233203/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(782629670707/500000000000:ℚ), (15652593414143/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7985491946249/2000000000000:ℚ) (15652593414140,15652593414143)) (right:=powerIntervalFromScaled (2495466233203/625000000000:ℚ) (15652593414140,15652593414143)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(137922343169/10000000000000:ℚ), (34480585793/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1/4:ℚ) (137922343169,137922343172)) (right:=powerIntervalFromScaled (1/4:ℚ) (137922343169,137922343172)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(137922343169/5000000000000:ℚ), (34480585793/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(17085091856521/2000000000000:ℚ), (42712729641307/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20020944898111/10000000000000:ℚ), (4004188979623/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17085091856521/2000000000000:ℚ) (20020944898111,20020944898114)) (right:=powerIntervalFromScaled (42712729641307/5000000000000:ℚ) (20020944898112,20020944898115)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(9771601016579/5000000000000:ℚ), (19543202033163/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(351705436407/156250000000:ℚ), (22509147930053/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-593189179379/2000000000000:ℚ), (-593189179377/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(5351055319731/5000000000000:ℚ), (2140422127893/2000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1783685106577/5000000000000:ℚ), (713474042631/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(601424316259/10000000000000:ℚ), (60142431627/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip14 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (5/4 : ℝ)≤t) (hhi : t≤(23/16 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (5/4 : ℝ) (23/16 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound14 (5/4 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (601424316259/10000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (5/4 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_left hp (by norm_num : 0<(5/4 : ℝ)) hi
  · intro u hu
    have bound := cyclicSlopeBound14 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have sign : (236733391877/2500000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    linarith only [sign]
  · linarith only [value]

private theorem cyclicDeficitBound15 (t : ℝ) (htI : (⟨(23/16:ℚ), (13/8:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(8952064687/5000000000000:ℚ), (2919807951291/10000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-5/8:ℚ), (-7/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(7/16:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(15345402042157/5000000000000:ℚ), (1793068537423/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23/16:ℚ) (30690804084314,30690804084317)) (right:=powerIntervalFromScaled (13/8:ℚ) (44826713435572,44826713435575)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(25345402042157/5000000000000:ℚ), (2593068537423/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(2113695553581/1250000000000:ℚ), (2288830195651/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (25345402042157/5000000000000:ℚ) (16909564428648,16909564428651)) (right:=powerIntervalFromScaled (2593068537423/400000000000:ℚ) (18310641565205,18310641565208)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(777360013451/10000000000000:ℚ), (1170143859473/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7/16:ℚ) (777360013451,777360013454)) (right:=powerIntervalFromScaled (5/8:ℚ) (2340287718943,2340287718946)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(777360013451/5000000000000:ℚ), (1170143859473/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(86704334623169/10000000000000:ℚ), (44915095017081/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(2011745680901/1000000000000:ℚ), (2034936736421/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86704334623169/10000000000000:ℚ) (20117456809010,20117456809013)) (right:=powerIntervalFromScaled (44915095017081/5000000000000:ℚ) (20349367364207,20349367364210)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(2639075720379/1250000000000:ℚ), (22861934632657/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(22617654341233/10000000000000:ℚ), (4575677348047/2000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(-1765780977203/10000000000000:ℚ), (7633759107/312500000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/8:ℚ), (9/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(5351055319731/10000000000000:ℚ), (8026582979599/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(1783685106577/10000000000000:ℚ), (2675527659867/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(8952064687/5000000000000:ℚ), (2919807951291/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip15 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (23/16 : ℝ)≤t) (hhi : t≤(13/8 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (23/16 : ℝ) (13/8 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have value := cyclicDeficitBound15 t (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hlo hhi)
  have low : (8952064687/5000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using value.1
  linarith only [low]

private theorem cyclicSlopeBound16 (t : ℝ) (htI : (⟨(13/8:ℚ), (2:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(-113446573767/400000000000:ℚ), (133490824333/156250000000:ℚ)⟩ : RatInterval).Contains (cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-1:ℚ), (-5/8:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(5/8:ℚ), (1:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(11206678358893/2500000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (44826713435572,44826713435575)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(16206678358893/2500000000000:ℚ), (10514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(4577660391301/2500000000000:ℚ), (535330647669/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16206678358893/2500000000000:ℚ) (18310641565204,18310641565207)) (right:=powerIntervalFromScaled (10514961459627/1000000000000:ℚ) (21413225906757,21413225906760)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(2340287718943/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (2340287718943,2340287718946)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(2340287718943/5000000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(89830190034153/10000000000000:ℚ), (52574807298137/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(10174683682103/5000000000000:ℚ), (535330647669/250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89830190034153/10000000000000:ℚ) (20349367364206,20349367364209)) (right:=powerIntervalFromScaled (52574807298137/5000000000000:ℚ) (21413225906757,21413225906760)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := p - v2
  have h36 : (⟨(209/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := t ^ v36
  have h38 : (⟨(13792834903253/5000000000000:ℚ), (5321850912267/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/8:ℚ) (27585669806506,27585669806509)) (right:=powerIntervalFromScaled (2:ℚ) (42574807298133,42574807298136)) htI h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v18 ^ v36
  have h40 : (⟨(7080769202401/2000000000000:ℚ), (12276246355191/2500000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4577660391301/2500000000000:ℚ) (35403846012005,35403846012008)) (right:=powerIntervalFromScaled (535330647669/250000000000:ℚ) (49104985420761,49104985420764)) h18 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v40
  have h42 : (⟨(5617692291349/10000000000000:ℚ), (6012737611007/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h40 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t - v2
  have h44 : (⟨(5/8:ℚ), (1:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub htI h2) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := (5/8 : ℝ)
  have h46 : (⟨(5/8:ℚ), (5/8:ℚ)⟩ : RatInterval).Contains v46 := by simpa [v46,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5/8:ℚ)
  let v48 : ℝ := v46 ^ v36
  have h48 : (⟨(3744460350309/10000000000000:ℚ), (468057543789/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5/8:ℚ) (3744460350309,3744460350312)) (right:=powerIntervalFromScaled (5/8:ℚ) (3744460350309,3744460350312)) h46 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := (0 : ℝ)
  have h50 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v50 := by simpa [v50,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  have h48SignedLo : signedNormPower p (5/8 : ℝ)=v48 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v48,v36,v46,v2,v50]
  have h48Lo : (3744460350309/10000000000000 : ℝ)≤v48 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.1
  let v56 : ℝ := v2 ^ v36
  have h56 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h2 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h56SignedHi : signedNormPower p (1 : ℝ)=v56 := by
    rw [signedNormPower_of_nonneg hp (by norm_num)] <;>
      norm_num [v56,v36,v2,v50]
  have h56Hi : v56≤(5000000000001/5000000000000 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h56.2
  have h44Lo : (5/8 : ℝ)≤v44 := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.1
  have h44Hi : v44≤(1 : ℝ) := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  let v64 : ℝ := signedNormPower p v44
  have h64 : (⟨(3744460350309/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := by
    have hl := h48Lo.trans_eq h48SignedLo.symm
    have hu := h56SignedHi.trans_le h56Hi
    have hm := signedNormPower_mono hp.le
    refine ⟨?_,?_⟩
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using hl.trans (hm h44Lo)
    · simpa [v64,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using (hm h44Hi).trans hu
  let v66 : ℝ := v4 * v64
  have h66 : (⟨(3744460350309/5000000000000:ℚ), (5000000000001/2500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v28 ^ v36
  have h68 : (⟨(44143971862309/10000000000000:ℚ), (12276246355191/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10174683682103/5000000000000:ℚ) (44143971862309,44143971862312)) (right:=powerIntervalFromScaled (535330647669/250000000000:ℚ) (49104985420761,49104985420764)) h28 h36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v66 / v68
  have h70 : (⟨(1525083580913/10000000000000:ℚ), (2265314963319/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h66 h68 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v42
  have h72 : (⟨(3507012943643/5000000000000:ℚ), (7507263671599/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h42) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v0 * v70
  have h74 : (⟨(428655242087/2500000000000:ℚ), (5093696613921/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h70) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := v72 - v74
  have h76 : (⟨(384065854673/2000000000000:ℚ), (265998127497/200000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h72 h74) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v30 / v6
  have h78 : (⟨(2378246808769/5000000000000:ℚ), (237824680877/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v76 - v78
  have h80 : (⟨(-113446573767/400000000000:ℚ), (133490824333/156250000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h76 h78) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v56,v64,v66,v68,v70,v72,v74,v76,v78,v80,p,cyclicLineSlope,cyclicA,cyclicB,signedCoordinatePower_rpow_mul hp₁,signedNormPower] using h80

private theorem cyclicDeficitBound16 (t : ℝ) (htI : (⟨(29/16:ℚ), (29/16:ℚ)⟩ : RatInterval).Contains t) :
    (⟨(457885236139/2000000000000:ℚ), (1144713090353/5000000000000:ℚ)⟩ : RatInterval).Contains (cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) t) := by
  let p : ℝ := (309/100 : ℝ)
  have hpI : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,p]
  have hp : 2<p := by norm_num [p]
  have hp₁ : 1<(309/100 : ℝ) := by norm_num
  let v0 : ℝ := (28107/25000 : ℝ)
  have h0 : (⟨(28107/25000:ℚ), (28107/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28107/25000:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(-13/16:ℚ), (-13/16:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := |v10|
  have h12 : (⟨(13/16:ℚ), (13/16:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_absolute h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := t ^ p
  have h14 : (⟨(62817271272849/10000000000000:ℚ), (15704317818213/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29/16:ℚ) (62817271272849,62817271272852)) (right:=powerIntervalFromScaled (29/16:ℚ) (62817271272849,62817271272852)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v4
  have h16 : (⟨(82817271272849/10000000000000:ℚ), (20704317818213/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h4) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v8
  have h18 : (⟨(619407603223/312500000000:ℚ), (19821043303139/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82817271272849/10000000000000:ℚ) (19821043303136,19821043303139)) (right:=powerIntervalFromScaled (20704317818213/2500000000000:ℚ) (19821043303136,19821043303139)) h16 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(5264464630651/10000000000000:ℚ), (2632232315327/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13/16:ℚ) (5264464630651,5264464630654)) (right:=powerIntervalFromScaled (13/16:ℚ) (5264464630651,5264464630654)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 * v20
  have h22 : (⟨(5264464630651/5000000000000:ℚ), (2632232315327/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v4 ^ p
  have h24 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(95678543857569/10000000000000:ℚ), (47839271928789/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v8
  have h28 : (⟨(20769006118717/10000000000000:ℚ), (20769006118721/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (95678543857569/10000000000000:ℚ) (20769006118717,20769006118720)) (right:=powerIntervalFromScaled (47839271928789/5000000000000:ℚ) (20769006118718,20769006118721)) h26 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v6 ^ v8
  have h30 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v0
  have h32 : (⟨(28107/12500:ℚ), (28107/12500:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h0) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v2
  have h34 : (⟨(15607/12500:ℚ), (15607/12500:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 * v18
  have h36 : (⟨(24747761826563/10000000000000:ℚ), (3093470228321/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h18) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v0 * v28
  have h38 : (⟨(23350178199151/10000000000000:ℚ), (5837544549789/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h0 h28) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v36 - v38
  have h40 : (⟨(1397583627407/10000000000000:ℚ), (1397583627417/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v4 - t
  have h42 : (⟨(3/16:ℚ), (3/16:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v30 * v42
  have h44 : (⟨(535105531973/2000000000000:ℚ), (2675527659867/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v6
  have h46 : (⟨(111480319161/1250000000000:ℚ), (891842553289/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v40 + v46
  have h48 : (⟨(457885236139/2000000000000:ℚ), (1144713090353/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_add h40 h46) (by decide +kernel) (by decide +kernel)
  simpa only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,p,cyclicLineDeficit,cyclicA,cyclicB] using h48

private theorem cyclicDerivativeStrip16 (t : ℝ) (ht : t∈Set.Icc (1/2:ℝ) 2)
    (hlo : (13/8 : ℝ)≤t) (hhi : t≤(2 : ℝ)) : cyclicRatio (309/100 : ℝ) t≤(28107/25000 : ℝ) := by
  have hp : 1<(309/100 : ℝ) := by norm_num
  have hi : t∈Set.Icc (13/8 : ℝ) (2 : ℝ) := ⟨hlo,hhi⟩
  apply cyclicRatio_le_of_lineDeficit hp ht
  have anchor := cyclicDeficitBound16 (29/16 : ℝ) (by norm_num [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero])
  have value : (457885236139/2000000000000 : ℝ)≤cyclicLineDeficit (309/100 : ℝ) (28107/25000 : ℝ) (29/16 : ℝ) := by
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using anchor.1
  apply cyclicLineDeficit_nonnegative_of_midpoint hp (by norm_num : 0<(13/8 : ℝ)) hi
    (L:=(133490824333/156250000000 : ℝ)) (by norm_num)
  · intro u hu
    have bound := cyclicSlopeBound16 u (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using And.intro hu.1 hu.2)
    have lo : (-113446573767/400000000000 : ℝ)≤cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.1
    have hi : cyclicLineSlope (309/100 : ℝ) (28107/25000 : ℝ) u≤(133490824333/156250000000 : ℝ) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using bound.2
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  · rw [show ((13/8 : ℝ)+(2 : ℝ))/2=(29/16 : ℝ) by norm_num]
    linarith only [value]

private theorem capAt300CellNoncyclic77d25To309d100 : cyclicConstant (309/100 : ℝ)≤(28107/25000 : ℝ) := by
  refine HlawkaSchatten.DiagonalCutoff4.cyclicConstant_upper_of_ratios
    (p:=(309/100 : ℝ)) (K:=(28107/25000 : ℝ)) (by norm_num) ?_
  intro t ht
  by_cases h0 : t≤(11/16 : ℝ)
  · exact cyclicDerivativeStrip0 t ht (by linarith only [ht.1]) h0
  by_cases h1 : t≤(25/32 : ℝ)
  · exact cyclicDerivativeStrip1 t ht (by linarith only [h0]) h1
  by_cases h2 : t≤(103/128 : ℝ)
  · exact cyclicDerivativeStrip2 t ht (by linarith only [h1]) h2
  by_cases h3 : t≤(53/64 : ℝ)
  · exact cyclicDerivativeStrip3 t ht (by linarith only [h2]) h3
  by_cases h4 : t≤(215/256 : ℝ)
  · exact cyclicDerivativeStrip4 t ht (by linarith only [h3]) h4
  by_cases h5 : t≤(433/512 : ℝ)
  · exact cyclicDerivativeStrip5 t ht (by linarith only [h4]) h5
  by_cases h6 : t≤(109/128 : ℝ)
  · exact cyclicDerivativeStrip6 t ht (by linarith only [h5]) h6
  by_cases h7 : t≤(439/512 : ℝ)
  · exact cyclicDerivativeStrip7 t ht (by linarith only [h6]) h7
  by_cases h8 : t≤(221/256 : ℝ)
  · exact cyclicDerivativeStrip8 t ht (by linarith only [h7]) h8
  by_cases h9 : t≤(7/8 : ℝ)
  · exact cyclicDerivativeStrip9 t ht (by linarith only [h8]) h9
  by_cases h10 : t≤(59/64 : ℝ)
  · exact cyclicDerivativeStrip10 t ht (by linarith only [h9]) h10
  by_cases h11 : t≤(31/32 : ℝ)
  · exact cyclicDerivativeStrip11 t ht (by linarith only [h10]) h11
  by_cases h12 : t≤(17/16 : ℝ)
  · exact cyclicDerivativeStrip12 t ht (by linarith only [h11]) h12
  by_cases h13 : t≤(5/4 : ℝ)
  · exact cyclicDerivativeStrip13 t ht (by linarith only [h12]) h13
  by_cases h14 : t≤(23/16 : ℝ)
  · exact cyclicDerivativeStrip14 t ht (by linarith only [h13]) h14
  by_cases h15 : t≤(13/8 : ℝ)
  · exact cyclicDerivativeStrip15 t ht (by linarith only [h14]) h15
  exact cyclicDerivativeStrip16 t ht (by linarith only [h15]) ht.2

theorem cyclicConstant_derivative_upper_300_cellNoncyclic77d25To309d100 {q : ℝ} (hq : 1<q) (hU : q≤(309/100 : ℝ)) :
    cyclicConstant q≤(28107/25000 : ℝ) :=
  (HlawkaSchatten.MiddlePrimal.cyclicConstant_monotone_exponent hq hU).trans capAt300CellNoncyclic77d25To309d100

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false

theorem stationary300_inputs_noncyclic77d25to309d100_by_row_floor {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P) orders signs) :
    OrderedChart p (14009/12500 : ℝ) (1215459/500000 : ℝ) (699987/1000000 : ℝ) (pairOrbitRow P) orders signs ∧
    (∀ i : Fin 3, (27/1000:ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i)) ∧
    PairMinimumGradientContext p (cyclicConstant p) κ P ∧
    (⟨(64117062500000000000000/74250022723013678888231:ℚ), (14009/15518:ℚ)⟩ : RatInterval).Contains (κ/(2*cyclicConstant p-1)) ∧
    (⟨(12500/15607:ℚ), (6250/7759:ℚ)⟩ : RatInterval).Contains (1/(2*cyclicConstant p-1)) := by
  have hp : 1<p := by linarith only [hL]
  have wideL : (3:ℝ)≤p := (by norm_num : (3:ℝ)≤(77/25 : ℝ)).trans hL
  have wideU : p≤31/10 := hU.trans (by norm_num)
  have floor (i : Fin 3) : (27/1000 : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤
      lpNorm p (pairOrbitRow P i) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (lpNorm_nonneg p _)).trans
      (Hlawka290.bridge_stationary_row_floor wideL wideU failure ordered i)
  have scalar := affine_scalar_bandLower300Noncyclic77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have kLower := kBound.le
  have fixed := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans_le kLower).le kLower
    hq₀ hq₁ envelope (by norm_num) main ordered failure.negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at fixed
  have hA : (1215459/500000 : ℝ)<3 := by norm_num
  have context := pairMinimumGradientContext_of_chart hp hk (hk.trans_le kLower) hA fixed
    failure.negative failure.cost failure.minimum
  have sumEq := fixed.raw.sum
  rw [Fin.sum_univ_three] at sumEq
  have total : lpNorm p (pairOrbitTotal P)≤(405153/500000 : ℝ)*
      (lpNorm p (pairOrbitRow P 0)+lpNorm p (pairOrbitRow P 1)+lpNorm p (pairOrbitRow P 2)) := by
    rw [sumEq,←pairOrbit_total_eq]
    linarith only [fixed.raw.total_cap]
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(5255997686161/5000000000000 : ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have κLower := pairOrbitMultiplier_lower_of_band (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
    (by norm_num) (by linarith only [hL]) hU ordinary hk.le kLower hq₀.le
    comparison P failure.mass failure.cost total
  have upper := cyclicConstant_derivative_upper_300_cellNoncyclic77d25To309d100 hp hU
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
    (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) (pairOrbitRow P) orders signs) :
    OrderedChart p (14009/12500 : ℝ) (1215459/500000 : ℝ) (699987/1000000 : ℝ) (pairOrbitRow P) orders signs ∧
    (∀ i : Fin 3, (27/1000:ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i)) ∧
    PairMinimumGradientContext p (cyclicConstant p) κ P ∧
    (⟨(64117062500000000000000/74250022723013678888231:ℚ), (14009/15518:ℚ)⟩ : RatInterval).Contains (κ/(2*cyclicConstant p-1)) ∧
    (⟨(12500/15607:ℚ), (6250/7759:ℚ)⟩ : RatInterval).Contains (1/(2*cyclicConstant p-1)) :=
  stationary300_inputs_noncyclic77d25to309d100_by_row_floor hL hU ordinary hκ failure ordered

#print axioms solution
