-- Prove2me | solution 1 for Hlawka290.bridge_moving_contact_07
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:27:55.38397+00:00
-- url     : https://prove2.me/submissions/88ae5291-197d-43bb-bf09-45f03ec45229

import Definitions.hex_92.hex_00.Def_Hlawka300MovingBernsteinCommon

set_option Elab.async false

section
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

def movingBernsteinMeanGainQ {n : ℕ} (gain : Fin n → Fin 7 → Fin 3 → ℚ)
    (r : Fin 7) (j : Fin 3) : ℚ :=
  (List.ofFn fun i : Fin n ↦ movingBernsteinWeightQ gain (i,r,j)).sum

def movingBernsteinMatrixFoldedQ (mean : Fin 7 → Fin 3 → ℚ)
    (a b : ℚ) (i j : Fin 8) : ℚ :=
  (List.ofFn fun r : Fin 7 ↦
    (List.ofFn fun l : Fin 3 ↦
      let u := movingContactFormQ a r l
      let v := movingContactFormQ b r l
      mean r l * (u i*v j+v i*u j)/2).sum).sum

theorem movingBernsteinMatrixQ_folded {n : ℕ} (gain : Fin n → Fin 7 → Fin 3 → ℚ)
    (a b : ℚ) (i j : Fin 8) :
    movingBernsteinMatrixQ gain a b i j =
      movingBernsteinMatrixFoldedQ (movingBernsteinMeanGainQ gain) a b i j := by
  unfold movingBernsteinMatrixQ movingBernsteinMatrixFoldedQ movingBernsteinMeanGainQ
  simp only [List.sum_ofFn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_div, ← Finset.sum_mul]


end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem contact300Cell7LoSlope (p : ℝ) (hpI : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0<contactRatioSlopeNumerator p (85851/100000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(85851/100000 : ℝ) := by norm_num
  let v0 : ℝ := (85851/100000 : ℝ)
  have h0 : (⟨(85851/100000:ℚ), (85851/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85851/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/379:ℚ), (250/757:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(14149/100000:ℚ), (14149/100000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6296742392513/10000000000000:ℚ), (787573251551/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85851/100000:ℚ) (6296742392513,6300586012408)) (right:=powerIntervalFromScaled (85851/100000:ℚ) (6296742392513,6300586012408)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(26296742392513/10000000000000:ℚ), (3287573251551/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(214936471847/156250000000:ℚ), (215037411589/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26296742392513/10000000000000:ℚ) (13755934198208,13761730087373)) (right:=powerIntervalFromScaled (3287573251551/1250000000000:ℚ) (13756597296797,13762394341696)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(13303639501/5000000000000:ℚ), (1676013753/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14149/100000:ℚ) (26607279002,26816220048)) (right:=powerIntervalFromScaled (14149/100000:ℚ) (26607279002,26816220048)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(13303639501/2500000000000:ℚ), (1676013753/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(40783907319927/5000000000000:ℚ), (16358856489759/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81567814639854,81794282448795)) (right:=powerIntervalFromScaled (2:ℚ) (81567814639854,81794282448795)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(40810514598929/5000000000000:ℚ), (81847914888891/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(9993009024887/5000000000000:ℚ), (400453106237/200000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40810514598929/5000000000000:ℚ) (19986018049774,20004308150840)) (right:=powerIntervalFromScaled (81847914888891/10000000000000:ℚ) (20004324242186,20022655311850)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(7183430523711/5000000000000:ℚ), (3593434853073/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14366861047422,14373739412292)) (right:=powerIntervalFromScaled (3:ℚ) (14366861047422,14373739412292)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(2394476841237/5000000000000:ℚ), (1197811617691/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(214936471847/78125000000:ℚ), (215037411589/78125000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(3744606542283/5000000000000:ℚ), (3769385316809/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(114149/100000:ℚ), (114149/100000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(5466542739007/10000000000000:ℚ), (5469159933913/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(1657354852859/2000000000000:ℚ), (8295851602689/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(507/250:ℚ), (254/125:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(7334500928951/10000000000000:ℚ), (1467795602243/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85851/100000:ℚ) (7334500928951,7338978011215)) (right:=powerIntervalFromScaled (85851/100000:ℚ) (7334500928951,7338978011215)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(477307117567/250000000000:ℚ), (19134900288953/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (214936471847/156250000000:ℚ) (19092284702680,19116653230236)) (right:=powerIntervalFromScaled (215037411589/156250000000:ℚ) (19110472610664,19134900288953)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(3833048941041/10000000000000:ℚ), (384394959823/1000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(4701264931/250000000000:ℚ), (189527316747/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14149/100000:ℚ) (188050597240,189527316747)) (right:=powerIntervalFromScaled (14149/100000:ℚ) (188050597240,189527316747)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(4701264931/125000000000:ℚ), (189527316747/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-189527316747/5000000000000:ℚ), (-4701264931/125000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(10181526476797/2500000000000:ℚ), (40991332457143/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9993009024887/5000000000000:ℚ) (40726105907188,40839065087690)) (right:=powerIntervalFromScaled (400453106237/200000000000:ℚ) (40877652646035,40991332457143)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-3722964669/400000000000:ℚ), (-45875697609/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(1724400524703/2000000000000:ℚ), (4317598034497/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(6457201486319/10000000000000:ℚ), (6509876254047/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(3833048941041/5000000000000:ℚ), (384394959823/500000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(77578492773/100000000000:ℚ), (1556194662637/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(321437728687/500000000000:ℚ), (6454979993067/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(555373313/2500000000000:ℚ), (81121680307/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Lo : (555373313/2500000000000 : ℝ)≤v72 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Lo
  simp only [zero_sub] at h72Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Lo]

theorem contact300Cell7HiSlope (p : ℝ) (hpI : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : contactRatioSlopeNumerator p (87451/100000 : ℝ)<0 := by
  have hCap : 0≤(1:ℝ)-(87451/100000 : ℝ) := by norm_num
  let v0 : ℝ := (87451/100000 : ℝ)
  have h0 : (⟨(87451/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (87451/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/379:ℚ), (250/757:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(12549/100000:ℚ), (12549/100000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6659334235801/10000000000000:ℚ), (1665726758917/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87451/100000:ℚ) (6659334235801,6662907035668)) (right:=powerIntervalFromScaled (87451/100000:ℚ) (6659334235801,6662907035668)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(26659334235801/10000000000000:ℚ), (6665726758917/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(13818204509371/10000000000000:ℚ), (6912360466029/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26659334235801/10000000000000:ℚ) (13818204509371,13824109115562)) (right:=powerIntervalFromScaled (6665726758917/2500000000000:ℚ) (13818815257727,13824720932058)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(18491955927/10000000000000:ℚ), (4661529339/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12549/100000:ℚ) (18491955927,18646117356)) (right:=powerIntervalFromScaled (12549/100000:ℚ) (18491955927,18646117356)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(18491955927/5000000000000:ℚ), (4661529339/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(40783907319927/5000000000000:ℚ), (16358856489759/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81567814639854,81794282448795)) (right:=powerIntervalFromScaled (2:ℚ) (81567814639854,81794282448795)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20401199637927/2500000000000:ℚ), (81831574683507/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(19984707179357/10000000000000:ℚ), (20021335096651/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20401199637927/2500000000000:ℚ) (19984707179357,20002994347595)) (right:=powerIntervalFromScaled (81831574683507/10000000000000:ℚ) (20003006975723,20021335096651)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(7183430523711/5000000000000:ℚ), (3593434853073/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14366861047422,14373739412292)) (right:=powerIntervalFromScaled (3:ℚ) (14366861047422,14373739412292)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(2394476841237/5000000000000:ℚ), (1197811617691/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(13818204509371/5000000000000:ℚ), (6912360466029/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(7615073922091/10000000000000:ℚ), (7664734684759/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(112549/100000:ℚ), (112549/100000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(5389919480087/10000000000000:ℚ), (5392499990381/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(842570451899/1000000000000:ℚ), (8434801451971/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := p - v4
  have h44 : (⟨(507/250:ℚ), (254/125:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h4) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v0 ^ v44
  have h46 : (⟨(1903733015003/2500000000000:ℚ), (7619017547733/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (87451/100000:ℚ) (7614932060012,7619017547733)) (right:=powerIntervalFromScaled (87451/100000:ℚ) (7614932060012,7619017547733)) h0 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v18 ^ v44
  have h48 : (⟨(9633983129947/5000000000000:ℚ), (3862279920463/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13818204509371/10000000000000:ℚ) (19267966259894,19292907568212)) (right:=powerIntervalFromScaled (6912360466029/5000000000000:ℚ) (19286398016068,19311399602315)) h18 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v48
  have h50 : (⟨(1971615785709/5000000000000:ℚ), (123570020393/312500000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h48 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v12 ^ v44
  have h52 : (⟨(147358004049/10000000000000:ℚ), (29717295967/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12549/100000:ℚ) (147358004049,148586479835)) (right:=powerIntervalFromScaled (12549/100000:ℚ) (147358004049,148586479835)) h12 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v6 * v52
  have h54 : (⟨(147358004049/5000000000000:ℚ), (29717295967/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v54
  have h56 : (⟨(-29717295967/1000000000000:ℚ), (-147358004049/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h54) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v28 ^ v44
  have h58 : (⟨(40720688896621/10000000000000:ℚ), (20492920269723/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19984707179357/10000000000000:ℚ) (40720688896621,40833622338977)) (right:=powerIntervalFromScaled (20021335096651/10000000000000:ℚ) (40872186739038,40985840539446)) h28 h44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v56 / v58
  have h60 : (⟨(-285071767/39062500000:ℚ), (-71906786397/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h58 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v50 + v32
  have h62 : (⟨(2183046313473/2500000000000:ℚ), (437274356167/500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_add h50 h32) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v62 * v36
  have h64 : (⟨(3324811810489/5000000000000:ℚ), (3351591924469/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h36) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v6 * v50
  have h66 : (⟨(1971615785709/2500000000000:ℚ), (123570020393/156250000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h50) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v66 - v60
  have h68 : (⟨(7958369929233/10000000000000:ℚ), (124710307461/156250000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h66 h60) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v42 * v68
  have h70 : (⟨(6705487347653/10000000000000:ℚ), (3366101383833/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h42 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v64 - v70
  have h72 : (⟨(-1290299167/156250000000:ℚ), (-460699743/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h70) (by decide +kernel) (by decide +kernel)
  have h72Hi : v72≤(-460699743/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h72.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72] at h72Hi
  simp only [zero_sub] at h72Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h72Hi]

theorem contact300Cell7MidLower : (2205583481/2000000000 : ℝ)≤(contactRatioNumerator (757/250 : ℝ) (86651/100000 : ℝ))/(contactRatioGap (757/250 : ℝ) (86651/100000 : ℝ)) := by
  have hCap : 0≤(1:ℝ)-(86651/100000 : ℝ) := by norm_num
  let v0 : ℝ := (757/250 : ℝ)
  have h0 : (⟨(757/250:ℚ), (757/250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (757/250:ℚ)
  let v2 : ℝ := (86651/100000 : ℝ)
  have h2 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v4 : ℝ := (0 : ℝ)
  have h4 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v6 : ℝ := (1 : ℝ)
  have h6 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v8 : ℝ := (2 : ℝ)
  have h8 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v10 : ℝ := (3 : ℝ)
  have h10 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v12 : ℝ := 1/v0
  have h12 : (⟨(250/757:ℚ), (250/757:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v6 - v2
  have h14 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h2) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ v0
  have h16 : (⟨(6480050604949/10000000000000:ℚ), (810006325619/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6480050604949,6480050604952)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6480050604949,6480050604952)) h2 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 + v8
  have h18 : (⟨(26480050604949/10000000000000:ℚ), (3310006325619/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h16 h8) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v18 ^ v12
  have h20 : (⟨(3448334323/2500000000:ℚ), (3448334323001/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26480050604949/10000000000000:ℚ) (13793337292000,13793337292003)) (right:=powerIntervalFromScaled (3310006325619/1250000000000:ℚ) (13793337292001,13793337292004)) h18 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v14 ^ v0
  have h22 : (⟨(22483233127/10000000000000:ℚ), (2248323313/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (22483233127,22483233130)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (22483233127,22483233130)) h14 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v8 * v22
  have h24 : (⟨(22483233127/5000000000000:ℚ), (2248323313/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v8 ^ v0
  have h26 : (⟨(40783907319927/5000000000000:ℚ), (81567814639857/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81567814639854,81567814639857)) (right:=powerIntervalFromScaled (2:ℚ) (81567814639854,81567814639857)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v24 + v26
  have h28 : (⟨(20403195276527/2500000000000:ℚ), (81612781106117/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_add h24 h26) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 ^ v12
  have h30 : (⟨(20003640524011/10000000000000:ℚ), (4000728104803/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20403195276527/2500000000000:ℚ) (20003640524011,20003640524014)) (right:=powerIntervalFromScaled (81612781106117/10000000000000:ℚ) (20003640524012,20003640524015)) h28 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v10 ^ v12
  have h32 : (⟨(14373739412289/10000000000000:ℚ), (3593434853073/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14373739412289,14373739412292)) (right:=powerIntervalFromScaled (3:ℚ) (14373739412289,14373739412292)) h10 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v10
  have h34 : (⟨(4791246470763/10000000000000:ℚ), (1197811617691/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h10 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v8 * v20
  have h36 : (⟨(3448334323/1250000000:ℚ), (3448334323001/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h20) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 - v30
  have h38 : (⟨(1516606811997/2000000000000:ℚ), (7583034059997/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v8 - v2
  have h40 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h8 h2) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v34 * v40
  have h42 : (⟨(1086165992429/2000000000000:ℚ), (5430829962147/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v20 - v42
  have h44 : (⟨(8362507329853/10000000000000:ℚ), (8362507329859/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h42) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 / v38
  have h46 : (⟨(1378489675717/1250000000000:ℚ), (5513958702881/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h46Lo : (1378489675717/1250000000000 : ℝ)≤v46 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h46.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46] at h46Lo
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h46Lo]

theorem contact300Cell7MidUpper (p : ℝ) (hpI : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : (contactRatioNumerator p (86651/100000 : ℝ))/(contactRatioGap p (86651/100000 : ℝ))≤(2769263643/2500000000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-(86651/100000 : ℝ) := by norm_num
  let v0 : ℝ := (86651/100000 : ℝ)
  have h0 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (1 : ℝ)
  have h4 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := (3 : ℝ)
  have h8 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v10 : ℝ := 1/p
  have h10 : (⟨(125/379:ℚ), (250/757:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 - v0
  have h12 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h0) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6476337780177/10000000000000:ℚ), (810006325619/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6476337780177,6480050604952)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6476337780177,6480050604952)) h0 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 + v6
  have h16 : (⟨(26476337780177/10000000000000:ℚ), (3310006325619/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h6) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(3446712185691/2500000000000:ℚ), (3448334323001/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26476337780177/10000000000000:ℚ) (13786848742764,13792698558759)) (right:=powerIntervalFromScaled (3310006325619/1250000000000:ℚ) (13787486362788,13793337292004)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v12 ^ p
  have h20 : (⟨(22302860019/10000000000000:ℚ), (2248323313/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (22302860019,22483233130)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (22302860019,22483233130)) h12 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v6 * v20
  have h22 : (⟨(22302860019/5000000000000:ℚ), (2248323313/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v6 ^ p
  have h24 : (⟨(40783907319927/5000000000000:ℚ), (16358856489759/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81567814639854,81794282448795)) (right:=powerIntervalFromScaled (2:ℚ) (81567814639854,81794282448795)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v22 + v24
  have h26 : (⟨(20403105089973/2500000000000:ℚ), (16367849783011/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h22 h24) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v26 ^ v10
  have h28 : (⟨(799412911101/400000000000:ℚ), (5005488790519/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20403105089973/2500000000000:ℚ) (19985322777525,20003611323035)) (right:=powerIntervalFromScaled (16367849783011/2000000000000:ℚ) (20003625656230,20021955162076)) h26 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v8 ^ v10
  have h30 : (⟨(7183430523711/5000000000000:ℚ), (3593434853073/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14366861047422,14373739412292)) (right:=powerIntervalFromScaled (3:ℚ) (14366861047422,14373739412292)) h8 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v30 / v8
  have h32 : (⟨(2394476841237/5000000000000:ℚ), (1197811617691/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h30 h8 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v6 * v18
  have h34 : (⟨(3446712185691/1250000000000:ℚ), (3448334323001/1250000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h18) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v34 - v28
  have h36 : (⟨(1887935580863/2500000000000:ℚ), (7601351806483/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h34 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v6 - v0
  have h38 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h6 h0) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v32 * v38
  have h40 : (⟨(5428231109547/10000000000000:ℚ), (5430829962147/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v18 - v40
  have h42 : (⟨(8356018780617/10000000000000:ℚ), (8365106182457/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h40) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v42 / v36
  have h44 : (⟨(10992806270971/10000000000000:ℚ), (11077054571207/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h42 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h44Hi : v44≤(11077054571207/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44] at h44Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  nlinarith only [h44Hi]

theorem contact300Cell7Rate (p : ℝ) (hpI : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (t : ℝ) (htI : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t) : |contactRatioRate p t|≤(169188609/2500000000 : ℝ) := by
  have hCap : 0≤(1:ℝ)-t := by
    have ht := htI.2
    norm_num at ht
    linarith only [ht]
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := 1/p
  have h8 : (⟨(125/379:ℚ), (250/757:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v2 - t
  have h10 : (⟨(12549/100000:ℚ), (14149/100000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 htI) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := t ^ p
  have h12 : (⟨(6296742392513/10000000000000:ℚ), (1665726758917/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85851/100000:ℚ) (6296742392513,6300586012408)) (right:=powerIntervalFromScaled (87451/100000:ℚ) (6659334235801,6662907035668)) htI hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v12 + v4
  have h14 : (⟨(26296742392513/10000000000000:ℚ), (6665726758917/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h4) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(214936471847/156250000000:ℚ), (6912360466029/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26296742392513/10000000000000:ℚ) (13755934198208,13761730087373)) (right:=powerIntervalFromScaled (6665726758917/2500000000000:ℚ) (13818815257727,13824720932058)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v10 ^ p
  have h18 : (⟨(18491955927/10000000000000:ℚ), (1676013753/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12549/100000:ℚ) (18491955927,18646117356)) (right:=powerIntervalFromScaled (14149/100000:ℚ) (26607279002,26816220048)) h10 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v4 * v18
  have h20 : (⟨(18491955927/5000000000000:ℚ), (1676013753/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(40783907319927/5000000000000:ℚ), (16358856489759/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81567814639854,81794282448795)) (right:=powerIntervalFromScaled (2:ℚ) (81567814639854,81794282448795)) h4 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v20 + v22
  have h24 : (⟨(20401199637927/2500000000000:ℚ), (81847914888891/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_add h20 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 ^ v8
  have h26 : (⟨(19984707179357/10000000000000:ℚ), (400453106237/200000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20401199637927/2500000000000:ℚ) (19984707179357,20002994347595)) (right:=powerIntervalFromScaled (81847914888891/10000000000000:ℚ) (20004324242186,20022655311850)) h24 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v6 ^ v8
  have h28 : (⟨(7183430523711/5000000000000:ℚ), (3593434853073/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14366861047422,14373739412292)) (right:=powerIntervalFromScaled (3:ℚ) (14366861047422,14373739412292)) h6 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 / v6
  have h30 : (⟨(2394476841237/5000000000000:ℚ), (1197811617691/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h28 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v4 * v16
  have h32 : (⟨(214936471847/78125000000:ℚ), (6912360466029/2500000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h16) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 - v26
  have h34 : (⟨(3744606542283/5000000000000:ℚ), (7664734684759/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h32 h26) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v4 - t
  have h36 : (⟨(112549/100000:ℚ), (114149/100000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 htI) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 * v36
  have h38 : (⟨(5389919480087/10000000000000:ℚ), (5469159933913/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h36) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v16 - v38
  have h40 : (⟨(1657354852859/2000000000000:ℚ), (8434801451971/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h16 h38) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := p - v2
  have h42 : (⟨(507/250:ℚ), (254/125:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h2) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := t ^ v42
  have h44 : (⟨(7334500928951/10000000000000:ℚ), (7619017547733/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85851/100000:ℚ) (7334500928951,7338978011215)) (right:=powerIntervalFromScaled (87451/100000:ℚ) (7614932060012,7619017547733)) htI h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v16 ^ v42
  have h46 : (⟨(477307117567/250000000000:ℚ), (3862279920463/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (214936471847/156250000000:ℚ) (19092284702680,19116653230236)) (right:=powerIntervalFromScaled (6912360466029/5000000000000:ℚ) (19286398016068,19311399602315)) h16 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v44 / v46
  have h48 : (⟨(949504059777/2500000000000:ℚ), (3990626405579/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h44 h46 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v10 ^ v42
  have h50 : (⟨(147358004049/10000000000000:ℚ), (189527316747/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12549/100000:ℚ) (147358004049,148586479835)) (right:=powerIntervalFromScaled (14149/100000:ℚ) (188050597240,189527316747)) h10 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 * v50
  have h52 : (⟨(147358004049/5000000000000:ℚ), (189527316747/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h50) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v0 - v52
  have h54 : (⟨(-189527316747/5000000000000:ℚ), (-147358004049/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h52) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v26 ^ v42
  have h56 : (⟨(40720688896621/10000000000000:ℚ), (40991332457143/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19984707179357/10000000000000:ℚ) (40720688896621,40833622338977)) (right:=powerIntervalFromScaled (400453106237/200000000000:ℚ) (40877652646035,40991332457143)) h26 h42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v54 / v56
  have h58 : (⟨(-93086498231/10000000000000:ℚ), (-71897152503/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h56 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v48 + v30
  have h60 : (⟨(4293484960791/5000000000000:ℚ), (8781872876343/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_add h48 h30) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v60 * v34
  have h62 : (⟨(1607741187337/2500000000000:ℚ), (3365536281623/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h34) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v4 * v48
  have h64 : (⟨(949504059777/1250000000000:ℚ), (3990626405579/5000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h48) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v64 - v58
  have h66 : (⟨(7667929630719/10000000000000:ℚ), (8074339309389/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h64 h58) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := v40 * v66
  have h68 : (⟨(3177120096213/5000000000000:ℚ), (1362108978611/2000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h40 h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v62 - v68
  have h70 : (⟨(-379580143707/10000000000000:ℚ), (18841618541/500000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h62 h68) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := v34 * v34
  have h72 : (⟨(5608831262603/10000000000000:ℚ), (234992631151/400000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h34 h34) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 / v72
  have h74 : (⟨(-676754435881/10000000000000:ℚ), (335927712189/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h70 h72 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h74Lo : (-676754435881/10000000000000 : ℝ)≤v74 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.1
  have h74Hi : v74≤(335927712189/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h74.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26,v28,v30,v32,v34,v36,v38,v40,v42,v44,v46,v48,v50,v52,v54,v56,v58,v60,v62,v64,v66,v68,v70,v72,v74] at h74Lo h74Hi
  simp only [zero_sub] at h74Lo h74Hi
  simp only [contactRatioRate,contactRatioSlopeNumerator,contactA_rate,contactB_rate,contactRatioNumerator,contactRatioGap,cyclicA,cyclicB,abs_of_nonneg hCap,pow_two]
  apply abs_le.mpr
  exact ⟨by nlinarith only [h74Lo],by nlinarith only [h74Hi]⟩

theorem contact300Cell7 (p : ℝ) (hpI : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    ∃ t∈Ioo (85851/100000 : ℝ) (87451/100000 : ℝ), IsLocalMax (cyclicRatio p) t ∧
      (2205583481/2000000000 : ℝ)≤cyclicRatio p t ∧ cyclicRatio p t≤(43290893/39062500 : ℝ) := by
  have hp0 : (757/250 : ℝ)≤p := by simpa using hpI.1
  have hp : 1<p := by linarith only [hp0]
  have hLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p (((85851/100000 : ℝ)+(87451/100000 : ℝ))/2) := by
    have a := contact300Cell7MidLower
    have b := cyclicRatio_monotone_exponent (by norm_num : 1<(757/250 : ℝ)) hp0
      (show (86651/100000 : ℝ)∈Icc (1/2:ℝ) 2 by constructor <;> norm_num)
    have midpoint : ((85851/100000 : ℝ)+(87451/100000 : ℝ))/2=(86651/100000 : ℝ) := by norm_num
    rw [midpoint]
    rw [contactRatio_eq (by norm_num : 1<(757/250 : ℝ)) (by norm_num : 0≤(86651/100000 : ℝ)) (by norm_num : (86651/100000 : ℝ)≤2)] at b
    exact a.trans b
  have hU : cyclicRatio p (((85851/100000 : ℝ)+(87451/100000 : ℝ))/2)≤(2769263643/2500000000 : ℝ) := by
    have midpoint : ((85851/100000 : ℝ)+(87451/100000 : ℝ))/2=(86651/100000 : ℝ) := by norm_num
    rw [midpoint,contactRatio_eq hp (by norm_num : 0≤(86651/100000 : ℝ)) (by norm_num : (86651/100000 : ℝ)≤2)]
    exact contact300Cell7MidUpper p hpI
  refine contact_of_certified_scalar_bounds (speed := (169188609/2500000000 : ℝ)) hp (by norm_num) (by norm_num) (by norm_num)
    (contact300Cell7LoSlope p hpI) (contact300Cell7HiSlope p hpI) hLo hU ?_ (by norm_num)
  intro s hs
  apply contact300Cell7Rate p hpI s
  constructor
  · simpa using hs.1
  · simpa using hs.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MatrixCertificate
namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
set_option Elab.async false

def moving300BernsteinCell7CertifiedGain : Fin 12 → Fin 7 → Fin 3 → ℚ := ![![![(77985789/400000000:ℚ),(77985789/400000000:ℚ),(278691723/1250000000:ℚ)],![(77985789/400000000:ℚ),(278691723/1250000000:ℚ),(77985789/400000000:ℚ)],![(975289/1000000000:ℚ),(29720369/2500000000:ℚ),(29720369/2500000000:ℚ)],![(278691723/1250000000:ℚ),(77985789/400000000:ℚ),(77985789/400000000:ℚ)],![(29720369/2500000000:ℚ),(975289/1000000000:ℚ),(29720369/2500000000:ℚ)],![(29720369/2500000000:ℚ),(29720369/2500000000:ℚ),(975289/1000000000:ℚ)],![(38015373/400000000:ℚ),(38015373/400000000:ℚ),(38015373/400000000:ℚ)]],![![(232994563/1250000000:ℚ),(232994563/1250000000:ℚ),(2122823243/10000000000:ℚ)],![(232994563/1250000000:ℚ),(2122823243/10000000000:ℚ),(232994563/1250000000:ℚ)],![(7431667/5000000000:ℚ),(150193779/10000000000:ℚ),(150193779/10000000000:ℚ)],![(2122823243/10000000000:ℚ),(232994563/1250000000:ℚ),(232994563/1250000000:ℚ)],![(150193779/10000000000:ℚ),(7431667/5000000000:ℚ),(150193779/10000000000:ℚ)],![(150193779/10000000000:ℚ),(150193779/10000000000:ℚ),(7431667/5000000000:ℚ)],![(211598249/2500000000:ℚ),(211598249/2500000000:ℚ),(211598249/2500000000:ℚ)]],![![(356630157/2000000000:ℚ),(356630157/2000000000:ℚ),(80910029/400000000:ℚ)],![(356630157/2000000000:ℚ),(80910029/400000000:ℚ),(356630157/2000000000:ℚ)],![(673851/312500000:ℚ),(46297911/2500000000:ℚ),(46297911/2500000000:ℚ)],![(80910029/400000000:ℚ),(356630157/2000000000:ℚ),(356630157/2000000000:ℚ)],![(46297911/2500000000:ℚ),(673851/312500000:ℚ),(46297911/2500000000:ℚ)],![(46297911/2500000000:ℚ),(46297911/2500000000:ℚ),(673851/312500000:ℚ)],![(757028091/10000000000:ℚ),(757028091/10000000000:ℚ),(757028091/10000000000:ℚ)]],![![(170688961/1000000000:ℚ),(170688961/1000000000:ℚ),(964406251/5000000000:ℚ)],![(170688961/1000000000:ℚ),(964406251/5000000000:ℚ),(170688961/1000000000:ℚ)],![(30151413/10000000000:ℚ),(28031261/1250000000:ℚ),(28031261/1250000000:ℚ)],![(964406251/5000000000:ℚ),(170688961/1000000000:ℚ),(170688961/1000000000:ℚ)],![(28031261/1250000000:ℚ),(30151413/10000000000:ℚ),(28031261/1250000000:ℚ)],![(28031261/1250000000:ℚ),(28031261/1250000000:ℚ),(30151413/10000000000:ℚ)],![(339903371/5000000000:ℚ),(339903371/5000000000:ℚ),(339903371/5000000000:ℚ)]],![![(817335509/5000000000:ℚ),(817335509/5000000000:ℚ),(460137413/2500000000:ℚ)],![(817335509/5000000000:ℚ),(460137413/2500000000:ℚ),(817335509/5000000000:ℚ)],![(40967187/10000000000:ℚ),(267776769/10000000000:ℚ),(267776769/10000000000:ℚ)],![(460137413/2500000000:ℚ),(817335509/5000000000:ℚ),(817335509/5000000000:ℚ)],![(267776769/10000000000:ℚ),(40967187/10000000000:ℚ),(267776769/10000000000:ℚ)],![(267776769/10000000000:ℚ),(267776769/10000000000:ℚ),(40967187/10000000000:ℚ)],![(12254701/200000000:ℚ),(12254701/200000000:ℚ),(12254701/200000000:ℚ)]],![![(388798599/2500000000:ℚ),(388798599/2500000000:ℚ),(1757543519/10000000000:ℚ)],![(388798599/2500000000:ℚ),(1757543519/10000000000:ℚ),(388798599/2500000000:ℚ)],![(54391597/10000000000:ℚ),(31620249/1000000000:ℚ),(31620249/1000000000:ℚ)],![(1757543519/10000000000:ℚ),(388798599/2500000000:ℚ),(388798599/2500000000:ℚ)],![(31620249/1000000000:ℚ),(54391597/10000000000:ℚ),(31620249/1000000000:ℚ)],![(31620249/1000000000:ℚ),(31620249/1000000000:ℚ),(54391597/10000000000:ℚ)],![(542437329/10000000000:ℚ),(542437329/10000000000:ℚ),(542437329/10000000000:ℚ)]],![![(737260929/5000000000:ℚ),(737260929/5000000000:ℚ),(1679411679/10000000000:ℚ)],![(737260929/5000000000:ℚ),(1679411679/10000000000:ℚ),(737260929/5000000000:ℚ)],![(17711703/2500000000:ℚ),(46247291/1250000000:ℚ),(46247291/1250000000:ℚ)],![(1679411679/10000000000:ℚ),(737260929/5000000000:ℚ),(737260929/5000000000:ℚ)],![(46247291/1250000000:ℚ),(17711703/2500000000:ℚ),(46247291/1250000000:ℚ)],![(46247291/1250000000:ℚ),(46247291/1250000000:ℚ),(17711703/2500000000:ℚ)],![(58286833/1250000000:ℚ),(58286833/1250000000:ℚ),(58286833/1250000000:ℚ)]],![![(348872567/2500000000:ℚ),(348872567/2500000000:ℚ),(802891017/5000000000:ℚ)],![(348872567/2500000000:ℚ),(802891017/5000000000:ℚ),(348872567/2500000000:ℚ)],![(22698181/2500000000:ℚ),(53696193/1250000000:ℚ),(53696193/1250000000:ℚ)],![(802891017/5000000000:ℚ),(348872567/2500000000:ℚ),(348872567/2500000000:ℚ)],![(53696193/1250000000:ℚ),(22698181/2500000000:ℚ),(53696193/1250000000:ℚ)],![(53696193/1250000000:ℚ),(53696193/1250000000:ℚ),(22698181/2500000000:ℚ)],![(199015703/5000000000:ℚ),(199015703/5000000000:ℚ),(199015703/5000000000:ℚ)]],![![(329603663/2500000000:ℚ),(329603663/2500000000:ℚ),(768167299/5000000000:ℚ)],![(329603663/2500000000:ℚ),(768167299/5000000000:ℚ),(329603663/2500000000:ℚ)],![(28679943/2500000000:ℚ),(247722579/5000000000:ℚ),(247722579/5000000000:ℚ)],![(768167299/5000000000:ℚ),(329603663/2500000000:ℚ),(329603663/2500000000:ℚ)],![(247722579/5000000000:ℚ),(28679943/2500000000:ℚ),(247722579/5000000000:ℚ)],![(247722579/5000000000:ℚ),(247722579/5000000000:ℚ),(28679943/2500000000:ℚ)],![(168802243/5000000000:ℚ),(168802243/5000000000:ℚ),(168802243/5000000000:ℚ)]],![![(1243553403/10000000000:ℚ),(1243553403/10000000000:ℚ),(1470801653/10000000000:ℚ)],![(1243553403/10000000000:ℚ),(1470801653/10000000000:ℚ),(1243553403/10000000000:ℚ)],![(35784191/2500000000:ℚ),(113612691/2000000000:ℚ),(113612691/2000000000:ℚ)],![(1470801653/10000000000:ℚ),(1243553403/10000000000:ℚ),(1243553403/10000000000:ℚ)],![(113612691/2000000000:ℚ),(35784191/2500000000:ℚ),(113612691/2000000000:ℚ)],![(113612691/2000000000:ℚ),(113612691/2000000000:ℚ),(35784191/2500000000:ℚ)],![(284642461/10000000000:ℚ),(284642461/10000000000:ℚ),(284642461/10000000000:ℚ)]],![![(1171112263/10000000000:ℚ),(1171112263/10000000000:ℚ),(1408913307/10000000000:ℚ)],![(1171112263/10000000000:ℚ),(1408913307/10000000000:ℚ),(1171112263/10000000000:ℚ)],![(88276237/5000000000:ℚ),(647852501/10000000000:ℚ),(647852501/10000000000:ℚ)],![(1408913307/10000000000:ℚ),(1171112263/10000000000:ℚ),(1171112263/10000000000:ℚ)],![(647852501/10000000000:ℚ),(88276237/5000000000:ℚ),(647852501/10000000000:ℚ)],![(647852501/10000000000:ℚ),(647852501/10000000000:ℚ),(88276237/5000000000:ℚ)],![(238579857/10000000000:ℚ),(238579857/10000000000:ℚ),(238579857/10000000000:ℚ)]],![![(44049951/400000000:ℚ),(44049951/400000000:ℚ),(1350421541/10000000000:ℚ)],![(44049951/400000000:ℚ),(1350421541/10000000000:ℚ),(44049951/400000000:ℚ)],![(215449843/10000000000:ℚ),(91898091/1250000000:ℚ),(91898091/1250000000:ℚ)],![(1350421541/10000000000:ℚ),(44049951/400000000:ℚ),(44049951/400000000:ℚ)],![(91898091/1250000000:ℚ),(215449843/10000000000:ℚ),(91898091/1250000000:ℚ)],![(91898091/1250000000:ℚ),(91898091/1250000000:ℚ),(215449843/10000000000:ℚ)],![(186339323/10000000000:ℚ),(186339323/10000000000:ℚ),(186339323/10000000000:ℚ)]]]

private def moving300BernsteinCell7CertifiedMean : Fin 7 → Fin 3 → ℚ :=
  ![![(48091980791/576000000000:ℚ),(48091980791/576000000000:ℚ),(274148030659/2880000000000:ℚ)],![(48091980791/576000000000:ℚ),(274148030659/2880000000000:ℚ),(48091980791/576000000000:ℚ)],![(-830074927/360000000000:ℚ),(-1913479153/144000000000:ℚ),(-1913479153/144000000000:ℚ)],![(274148030659/2880000000000:ℚ),(48091980791/576000000000:ℚ),(48091980791/576000000000:ℚ)],![(-1913479153/144000000000:ℚ),(-830074927/360000000000:ℚ),(-1913479153/144000000000:ℚ)],![(-1913479153/144000000000:ℚ),(-1913479153/144000000000:ℚ),(-830074927/360000000000:ℚ)],![(132244581/4000000000:ℚ),(132244581/4000000000:ℚ),(132244581/4000000000:ℚ)]]

private theorem moving300BernsteinCell7CertifiedMeanEq : movingBernsteinMeanGainQ moving300BernsteinCell7CertifiedGain = moving300BernsteinCell7CertifiedMean := by
  have entry : ∀ r j, movingBernsteinMeanGainQ moving300BernsteinCell7CertifiedGain r j = moving300BernsteinCell7CertifiedMean r j := by decide +kernel
  exact funext fun r ↦ funext (entry r)

private def moving300BernsteinCell7CertifiedLeft : Fin 8 → Fin 8 → ℤ :=
  ![![(293493266:ℤ),(0:ℤ),(1103187:ℤ),(-86064986:ℤ),(-143451509:ℤ),(1103187:ℤ),(-143451509:ℤ),(-86064986:ℤ)],![(0:ℤ),(1279613133:ℤ),(647234751:ℤ),(-144554696:ℤ),(889693904:ℤ),(632378382:ℤ),(389919229:ℤ),(144554696:ℤ)],![(1103187:ℤ),(647234751:ℤ),(928749358:ℤ),(-1103187:ℤ),(281514607:ℤ),(714262017:ℤ),(214487341:ℤ),(0:ℤ)],![(-86064986:ℤ),(-144554696:ℤ),(-1103187:ℤ),(293493266:ℤ),(-1103187:ℤ),(-144554696:ℤ),(0:ℤ),(-86064986:ℤ)],![(-143451509:ℤ),(889693904:ℤ),(281514607:ℤ),(-1103187:ℤ),(913892989:ℤ),(456946494:ℤ),(199630972:ℤ),(144554696:ℤ)],![(1103187:ℤ),(632378382:ℤ),(714262017:ℤ),(-144554696:ℤ),(456946494:ℤ),(913892989:ℤ),(24199084:ℤ),(143451509:ℤ)],![(-143451509:ℤ),(389919229:ℤ),(214487341:ℤ),(0:ℤ),(199630972:ℤ),(24199084:ℤ),(414118313:ℤ),(143451509:ℤ)],![(-86064986:ℤ),(144554696:ℤ),(0:ℤ),(-86064986:ℤ),(144554696:ℤ),(143451509:ℤ),(143451509:ℤ),(293493266:ℤ)]]

private theorem moving300BernsteinCell7CertifiedLeftSymmetric : ∀ i j, moving300BernsteinCell7CertifiedLeft i j=moving300BernsteinCell7CertifiedLeft j i := by decide +kernel

private theorem moving300BernsteinCell7CertifiedLeftRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell7CertifiedGain (85851/100000:ℚ) (85851/100000:ℚ) i j-(moving300BernsteinCell7CertifiedLeft i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell7CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell7CertifiedLeftChecked :
    check 8 (fun i j => moving300BernsteinCell7CertifiedLeft i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell7CertifiedMiddle : Fin 8 → Fin 8 → ℤ :=
  ![![(291098852:ℤ),(0:ℤ),(-3409545:ℤ),(-84867779:ℤ),(-144776958:ℤ),(-3409545:ℤ),(-144776958:ℤ),(-84867779:ℤ)],![(0:ℤ),(1278917152:ℤ),(646471983:ℤ),(-141367413:ℤ),(886268519:ℤ),(632445169:ℤ),(392648633:ℤ),(141367413:ℤ)],![(-3409545:ℤ),(646471983:ℤ),(926373385:ℤ),(3409545:ℤ),(279901403:ℤ),(709996635:ℤ),(216376750:ℤ),(0:ℤ)],![(-84867779:ℤ),(-141367413:ℤ),(3409545:ℤ),(291098852:ℤ),(3409545:ℤ),(-141367413:ℤ),(0:ℤ),(-84867779:ℤ)],![(-144776958:ℤ),(886268519:ℤ),(279901403:ℤ),(3409545:ℤ),(912346572:ℤ),(456173286:ℤ),(202349937:ℤ),(141367413:ℤ)],![(-3409545:ℤ),(632445169:ℤ),(709996635:ℤ),(-141367413:ℤ),(456173286:ℤ),(912346572:ℤ),(26078054:ℤ),(144776958:ℤ)],![(-144776958:ℤ),(392648633:ℤ),(216376750:ℤ),(0:ℤ),(202349937:ℤ),(26078054:ℤ),(418726687:ℤ),(144776958:ℤ)],![(-84867779:ℤ),(141367413:ℤ),(0:ℤ),(-84867779:ℤ),(141367413:ℤ),(144776958:ℤ),(144776958:ℤ),(291098852:ℤ)]]

private theorem moving300BernsteinCell7CertifiedMiddleSymmetric : ∀ i j, moving300BernsteinCell7CertifiedMiddle i j=moving300BernsteinCell7CertifiedMiddle j i := by decide +kernel

private theorem moving300BernsteinCell7CertifiedMiddleRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell7CertifiedGain (85851/100000:ℚ) (87451/100000:ℚ) i j-(moving300BernsteinCell7CertifiedMiddle i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell7CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell7CertifiedMiddleChecked :
    check 8 (fun i j => moving300BernsteinCell7CertifiedMiddle i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

private def moving300BernsteinCell7CertifiedRight : Fin 8 → Fin 8 → ℤ :=
  ![![(288735931:ℤ),(0:ℤ),(-7873856:ℤ),(-83686318:ℤ),(-146103587:ℤ),(-7873856:ℤ),(-146103587:ℤ),(-83686318:ℤ)],![(0:ℤ),(1278378656:ℤ),(645786776:ℤ),(-138229731:ℤ),(882959050:ℤ),(632591880:ℤ),(395419606:ℤ),(138229731:ℤ)],![(-7873856:ℤ),(645786776:ℤ),(924152538:ℤ),(7873856:ℤ),(278365761:ℤ),(705845991:ℤ),(218306546:ℤ),(0:ℤ)],![(-83686318:ℤ),(-138229731:ℤ),(7873856:ℤ),(288735931:ℤ),(7873856:ℤ),(-138229731:ℤ),(0:ℤ),(-83686318:ℤ)],![(-146103587:ℤ),(882959050:ℤ),(278365761:ℤ),(7873856:ℤ),(910957641:ℤ),(455478821:ℤ),(205111650:ℤ),(138229731:ℤ)],![(-7873856:ℤ),(632591880:ℤ),(705845991:ℤ),(-138229731:ℤ),(455478821:ℤ),(910957641:ℤ),(27998591:ℤ),(146103587:ℤ)],![(-146103587:ℤ),(395419606:ℤ),(218306546:ℤ),(0:ℤ),(205111650:ℤ),(27998591:ℤ),(423418196:ℤ),(146103587:ℤ)],![(-83686318:ℤ),(138229731:ℤ),(0:ℤ),(-83686318:ℤ),(138229731:ℤ),(146103587:ℤ),(146103587:ℤ),(288735931:ℤ)]]

private theorem moving300BernsteinCell7CertifiedRightSymmetric : ∀ i j, moving300BernsteinCell7CertifiedRight i j=moving300BernsteinCell7CertifiedRight j i := by decide +kernel

private theorem moving300BernsteinCell7CertifiedRightRounding :
    ∀ i j, |(2000000000:ℚ)*movingBernsteinMatrixQ moving300BernsteinCell7CertifiedGain (87451/100000:ℚ) (87451/100000:ℚ) i j-(moving300BernsteinCell7CertifiedRight i j:ℚ)|≤1 := by
  simp_rw [movingBernsteinMatrixQ_folded, moving300BernsteinCell7CertifiedMeanEq]
  decide +kernel

private theorem moving300BernsteinCell7CertifiedRightChecked :
    check 8 (fun i j => moving300BernsteinCell7CertifiedRight i j-(if i=j then (8:ℤ) else 0))=true := by decide +kernel

theorem moving300BernsteinCell7CertifiedControls (Z : Triple) (hZ : averageOffDiagonal Z=0) :
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell7CertifiedGain i r j:ℝ)) ((85851/100000:ℚ):ℚ) ((85851/100000:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell7CertifiedGain i r j:ℝ)) ((85851/100000:ℚ):ℚ) ((87451/100000:ℚ):ℚ) Z ∧
  0≤movingBernsteinControl (fun i r j ↦ (moving300BernsteinCell7CertifiedGain i r j:ℝ)) ((87451/100000:ℚ):ℚ) ((87451/100000:ℚ):ℚ) Z := by
  refine ⟨?_,?_,?_⟩
  · exact movingBernsteinControl_of_rational moving300BernsteinCell7CertifiedGain (85851/100000:ℚ) (85851/100000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell7CertifiedLeft moving300BernsteinCell7CertifiedLeftSymmetric moving300BernsteinCell7CertifiedLeftRounding moving300BernsteinCell7CertifiedLeftChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell7CertifiedGain (85851/100000:ℚ) (87451/100000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell7CertifiedMiddle moving300BernsteinCell7CertifiedMiddleSymmetric moving300BernsteinCell7CertifiedMiddleRounding moving300BernsteinCell7CertifiedMiddleChecked
  · exact movingBernsteinControl_of_rational moving300BernsteinCell7CertifiedGain (87451/100000:ℚ) (87451/100000:ℚ) hZ
      (by norm_num : (0:ℚ)<2000000000) moving300BernsteinCell7CertifiedRight moving300BernsteinCell7CertifiedRightSymmetric moving300BernsteinCell7CertifiedRightRounding moving300BernsteinCell7CertifiedRightChecked

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell7Weight0Corner0 : MinorBoxPowers := ⟨⟨(5933367274056,5937454667288),(5933367274056,5937454667288)⟩,⟨(9552095391558,9552672876657),(9552095391558,9552672876657)⟩,⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(8242612203691,8248789057246),(8242612203691,8248789057246)⟩,⟨(49137223795996,49157640060550),(49153946037416,49174373615863)⟩⟩
private theorem minor300Cell7Weight0Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1617179363/10000000000 : ℝ)≤minorWeight p (252553/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (252553/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1617179363/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight0Corner0.range
    (RatInterval.point (252553/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight0Corner1 : MinorBoxPowers := ⟨⟨(5933367274056,5937454667288),(5933367274056,5937454667288)⟩,⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(8501814667524,8507164764762),(8501814667524,8507164764762)⟩,⟨(52045360221111,52067765975925),(52062619959974,52085037651448)⟩⟩
private theorem minor300Cell7Weight0Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1617179363/10000000000 : ℝ)≤minorWeight p (252553/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (252553/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1617179363/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight0Corner1.range
    (RatInterval.point (252553/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight0Corner2 : MinorBoxPowers := ⟨⟨(7051642114970,7054892615778),(7051642114970,7054892615778)⟩,⟨(9552095391558,9552672876657),(9552095391558,9552672876657)⟩,⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(8741557904700,8746116109848),(8741557904700,8746116109848)⟩,⟨(52724164261445,52747040591692),(52738643224672,52761529617305)⟩⟩
private theorem minor300Cell7Weight0Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1617179363/10000000000 : ℝ)≤minorWeight p (267353/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (267353/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1617179363/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight0Corner2.range
    (RatInterval.point (267353/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight0Corner3 : MinorBoxPowers := ⟨⟨(7051642114970,7054892615778),(7051642114970,7054892615778)⟩,⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(9016450534687,9020069525582),(9016450534687,9020069525582)⟩,⟨(55714236639859,55739212592902),(55729190971730,55754177532906)⟩⟩
private theorem minor300Cell7Weight0Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1617179363/10000000000 : ℝ)≤minorWeight p (267353/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (267353/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1617179363/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight0Corner3.range
    (RatInterval.point (267353/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight0 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1617179363/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight0Corner0Sound p hp) (minor300Cell7Weight0Corner1Sound p hp) (minor300Cell7Weight0Corner2Sound p hp) (minor300Cell7Weight0Corner3Sound p hp)

private def minor300Cell7Weight1Corner0 : MinorBoxPowers := ⟨⟨(9552095391558,9552672876657),(9552095391558,9552672876657)⟩,⟨(9552095391558,9552672876657),(9552095391558,9552672876657)⟩,⟨(7051642114970,7054892615778),(7051642114970,7054892615778)⟩,⟨(9692869814613,9694041841658),(9692869814613,9694041841658)⟩,⟨(49800611965002,49821478197660),(49814618611300,49835494369477)⟩⟩
private theorem minor300Cell7Weight1Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (73973601/400000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (267353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (267353/300000:ℚ))
  have h0 : (((73973601/400000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (267353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight1Corner1 : MinorBoxPowers := ⟨⟨(9552095391558,9552672876657),(9552095391558,9552672876657)⟩,⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(7051642114970,7054892615778),(7051642114970,7054892615778)⟩,⟨(9997678008358,9997687007288),(9997678008358,9997687007288)⟩,⟨(52724164261445,52747040591692),(52738643224672,52761529617305)⟩⟩
private theorem minor300Cell7Weight1Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (73973601/400000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (267353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (267353/300000:ℚ))
  have h0 : (((73973601/400000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (267353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight1Corner2 : MinorBoxPowers := ⟨⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(9552095391558,9552672876657),(9552095391558,9552672876657)⟩,⟨(7051642114970,7054892615778),(7051642114970,7054892615778)⟩,⟨(9997678008358,9997687007288),(9997678008358,9997687007288)⟩,⟨(52724164261445,52747040591692),(52738643224672,52761529617305)⟩⟩
private theorem minor300Cell7Weight1Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (73973601/400000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (267353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (267353/300000:ℚ))
  have h0 : (((73973601/400000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (267353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight1Corner3 : MinorBoxPowers := ⟨⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(10461143894800,10461766921025),(10461143894800,10461766921025)⟩,⟨(7051642114970,7054892615778),(7051642114970,7054892615778)⟩,⟨(10310843209499,10312071395837),(10310843209499,10312071395837)⟩,⟨(55714236639859,55739212592902),(55729190971730,55754177532906)⟩⟩
private theorem minor300Cell7Weight1Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (73973601/400000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (267353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (267353/300000:ℚ))
  have h0 : (((73973601/400000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (267353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight1 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (73973601/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight1Corner0Sound p hp) (minor300Cell7Weight1Corner1Sound p hp) (minor300Cell7Weight1Corner2Sound p hp) (minor300Cell7Weight1Corner3Sound p hp)

private theorem minor300Cell7Weight2First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (51947/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (51947/300000 : ℝ)
  have h2 : (⟨(51947/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (51947/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7656786237/10000000000000:ℚ), (49430379953/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28147/300000:ℚ) (7656786237,7729604613)) (right:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(77919065051823/10000000000000:ℚ), (78130678843509/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (77919065051823,78130678843509)) (right:=powerIntervalFromScaled (197/100:ℚ) (77919065051823,78130678843509)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3896336091903/500000000000:ℚ), (39090054611731/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3204346801981/400000000000:ℚ), (80681872718613/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(24542438417/5000000000000:ℚ), (49430379953/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) (right:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(197713883887/10000000000000:ℚ), (199303291971/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(39954683378777/5000000000000:ℚ), (40242079417363/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (39954683378777/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight2Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((51947/300000 : ℝ)^p+(197/100 : ℝ)^p) (51947/300000 : ℝ) := by
  let v0 : ℝ := (51947/300000 : ℝ)
  have h0 : (⟨(51947/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (51947/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(24542438417/5000000000000:ℚ), (49430379953/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) (right:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(77919065051823/10000000000000:ℚ), (78130678843509/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (77919065051823,78130678843509)) (right:=powerIntervalFromScaled (197/100:ℚ) (77919065051823,78130678843509)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77968149928657/10000000000000:ℚ), (39090054611731/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(80151258126659/10000000000000:ℚ), (80681872718613/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(197713883887/10000000000000:ℚ), (199303291971/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(312312323573/39062500000:ℚ), (40242079417363/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (312312323573/39062500000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight2Data : MinorBoxPowers := ⟨⟨(49084876834,49430379953),(49084876834,49430379953)⟩,⟨(49084876834,49430379953),(49084876834,49430379953)⟩,⟨(77919065051823,78130678843509),(77919065051823,78130678843509)⟩,⟨(268002313871,271788470670),(268002313871,271788470670)⟩,⟨(308840532488009,309117084548086),(310245124542911,310523302009867)⟩⟩

theorem minor300Cell7Weight2 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(4400143/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight2First p hp y hy)
  have boundY : minorWeight p (51947/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (51947/300000 : ℝ) (51947/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (51947/300000 : ℝ) y,minorWeight_swap p (51947/300000 : ℝ) (51947/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(51947/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (51947/300000:ℚ)) (RatInterval.point_contains (51947/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor300Cell7Weight2Data.range (RatInterval.point (51947/300000:ℚ)) (RatInterval.point (51947/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((4400143/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight3First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(28147/300000 : ℝ)^p) (51947/300000 : ℝ) := by
  let v0 : ℝ := (28147/300000 : ℝ)
  have h0 : (⟨(28147/300000:ℚ), (28147/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28147/300000:ℚ)
  let v2 : ℝ := (51947/300000 : ℝ)
  have h2 : (⟨(51947/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (51947/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(77919065051823/10000000000000:ℚ), (85571271845167/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (77919065051823,78130678843509)) (right:=powerIntervalFromScaled (203/100:ℚ) (85329264613198,85571271845167)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7656786237/10000000000000:ℚ), (7729604613/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28147/300000:ℚ) (7656786237,7729604613)) (right:=powerIntervalFromScaled (28147/300000:ℚ) (7656786237,7729604613)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3896336091903/500000000000:ℚ), (4278950072489/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3204346801981/400000000000:ℚ), (88317529496173/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(24542438417/5000000000000:ℚ), (49430379953/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) (right:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(197713883887/10000000000000:ℚ), (199303291971/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(39954683378777/5000000000000:ℚ), (44059907806143/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (39954683378777/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight3Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((51947/300000 : ℝ)^p+(28147/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (51947/300000 : ℝ)
  have h0 : (⟨(51947/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (51947/300000:ℚ)
  let v2 : ℝ := (28147/300000 : ℝ)
  have h2 : (⟨(28147/300000:ℚ), (28147/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28147/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(24542438417/5000000000000:ℚ), (49430379953/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) (right:=powerIntervalFromScaled (51947/300000:ℚ) (49084876834,49430379953)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(7656786237/10000000000000:ℚ), (7729604613/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28147/300000:ℚ) (7656786237,7729604613)) (right:=powerIntervalFromScaled (28147/300000:ℚ) (7656786237,7729604613)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(56741663071/10000000000000:ℚ), (28579992283/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(14582607409/2500000000000:ℚ), (58989104073/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(77919065051823/10000000000000:ℚ), (78130678843509/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (77919065051823,78130678843509)) (right:=powerIntervalFromScaled (197/100:ℚ) (77919065051823,78130678843509)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(313857994028743/10000000000000:ℚ), (315022897097029/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-314964566667393/10000000000000:ℚ), (-31379900492467/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-31379900492467/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight3Data : MinorBoxPowers := ⟨⟨(49084876834,49430379953),(49084876834,49430379953)⟩,⟨(77919065051823,78130678843509),(77919065051823,78130678843509)⟩,⟨(7656786237,7729604613),(7656786237,7729604613)⟩,⟨(3295781542558,3309990866910),(3295781542558,3309990866910)⟩,⟨(308566745620878,308842981046372),(309969033714911,310246891555604)⟩⟩

theorem minor300Cell7Weight3 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(28147/300000 : ℝ)^p) : minorWeight p x y z≤(107269851/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(28147/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight3First p hp y hy)
  have boundY : minorWeight p (51947/300000 : ℝ) y (28147/300000 : ℝ)≤minorWeight p (51947/300000 : ℝ) (197/100 : ℝ) (28147/300000 : ℝ) := by
    rw [minorWeight_swap p (51947/300000 : ℝ) y,minorWeight_swap p (51947/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(51947/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (51947/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (28147/300000:ℚ))
  have exactUpper : ((minor300Cell7Weight3Data.range (RatInterval.point (51947/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (28147/300000:ℚ))).hi:ℝ)≤
      (((107269851/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight4Corner0 : MinorBoxPowers := ⟨⟨(12582693051433,12586512273992),(12582693051433,12586512273992)⟩,⟨(12582693051433,12586512273992),(12582693051433,12586512273992)⟩,⟨(16854566669659,16866193795571),(16854566669659,16866193795571)⟩,⟨(11688152801526,11695249284193),(11688152801526,11695249284193)⟩,⟨(109904203592131,109972965234467),(109988354439806,110057190710795)⟩⟩
private theorem minor300Cell7Weight4Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (38015373/400000000 : ℝ)≤minorWeight p (323647/300000 : ℝ) (323647/300000 : ℝ) (356447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (323647/300000:ℚ))
    (RatInterval.point_contains (323647/300000:ℚ)) (RatInterval.point_contains (356447/300000:ℚ))
  have h0 : (((38015373/400000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight4Corner0.range
    (RatInterval.point (323647/300000:ℚ)) (RatInterval.point (323647/300000:ℚ))
    (RatInterval.point (356447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight4Corner1 : MinorBoxPowers := ⟨⟨(12582693051433,12586512273992),(12582693051433,12586512273992)⟩,⟨(16854566669659,16866193795571),(16854566669659,16866193795571)⟩,⟨(16854566669659,16866193795571),(16854566669659,16866193795571)⟩,⟨(12907529113653,12920353897679),(12907529113653,12920353897679)⟩,⟨(129188891500658,129275171800200),(129315074569658,129401472105031)⟩⟩
private theorem minor300Cell7Weight4Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (38015373/400000000 : ℝ)≤minorWeight p (323647/300000 : ℝ) (356447/300000 : ℝ) (356447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (323647/300000:ℚ))
    (RatInterval.point_contains (356447/300000:ℚ)) (RatInterval.point_contains (356447/300000:ℚ))
  have h0 : (((38015373/400000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight4Corner1.range
    (RatInterval.point (323647/300000:ℚ)) (RatInterval.point (356447/300000:ℚ))
    (RatInterval.point (356447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight4Corner2 : MinorBoxPowers := ⟨⟨(16854566669659,16866193795571),(16854566669659,16866193795571)⟩,⟨(12582693051433,12586512273992),(12582693051433,12586512273992)⟩,⟨(16854566669659,16866193795571),(16854566669659,16866193795571)⟩,⟨(12907529113653,12920353897679),(12907529113653,12920353897679)⟩,⟨(129188891500658,129275171800200),(129315074569658,129401472105031)⟩⟩
private theorem minor300Cell7Weight4Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (38015373/400000000 : ℝ)≤minorWeight p (356447/300000 : ℝ) (323647/300000 : ℝ) (356447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (356447/300000:ℚ))
    (RatInterval.point_contains (323647/300000:ℚ)) (RatInterval.point_contains (356447/300000:ℚ))
  have h0 : (((38015373/400000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight4Corner2.range
    (RatInterval.point (356447/300000:ℚ)) (RatInterval.point (323647/300000:ℚ))
    (RatInterval.point (356447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight4Corner3 : MinorBoxPowers := ⟨⟨(16854566669659,16866193795571),(16854566669659,16866193795571)⟩,⟨(16854566669659,16866193795571),(16854566669659,16866193795571)⟩,⟨(16854566669659,16866193795571),(16854566669659,16866193795571)⟩,⟨(14254117878921,14273791074030),(14254117878921,14273791074030)⟩,⟨(149704279637869,149810022581634),(149876760336680,149982670174500)⟩⟩
private theorem minor300Cell7Weight4Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (38015373/400000000 : ℝ)≤minorWeight p (356447/300000 : ℝ) (356447/300000 : ℝ) (356447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (356447/300000:ℚ))
    (RatInterval.point_contains (356447/300000:ℚ)) (RatInterval.point_contains (356447/300000:ℚ))
  have h0 : (((38015373/400000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight4Corner3.range
    (RatInterval.point (356447/300000:ℚ)) (RatInterval.point (356447/300000:ℚ))
    (RatInterval.point (356447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight4 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (38015373/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight4Corner0Sound p hp) (minor300Cell7Weight4Corner1Sound p hp) (minor300Cell7Weight4Corner2Sound p hp) (minor300Cell7Weight4Corner3Sound p hp)

private def minor300Cell7Weight5Corner0 : MinorBoxPowers := ⟨⟨(5584320286684,5588614218927),(5584320286684,5588614218927)⟩,⟨(9117838559115,9118949515340),(9117838559115,9118949515340)⟩,⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(7947396318668,7954476372005),(7947396318668,7954476372005)⟩,⟨(48166752989043,48186515216906),(48187766129254,48207542464951)⟩⟩
private theorem minor300Cell7Weight5Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (773051611/5000000000 : ℝ)≤minorWeight p (247553/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (247553/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((773051611/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight5Corner0.range
    (RatInterval.point (247553/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight5Corner1 : MinorBoxPowers := ⟨⟨(5584320286684,5588614218927),(5584320286684,5588614218927)⟩,⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(8455211137727,8460712161011),(8455211137727,8460712161011)⟩,⟨(54005672626362,54029443549320),(54028270924969,54052057695104)⟩⟩
private theorem minor300Cell7Weight5Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (773051611/5000000000 : ℝ)≤minorWeight p (247553/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (247553/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((773051611/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight5Corner1.range
    (RatInterval.point (247553/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight5Corner2 : MinorBoxPowers := ⟨⟨(7459145440668,7462030702378),(7459145440668,7462030702378)⟩,⟨(9117838559115,9118949515340),(9117838559115,9118949515340)⟩,⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(8770325006921,8774786471225),(8770325006921,8774786471225)⟩,⟨(54190855140918,54214755996794),(54208251763108,54232164833786)⟩⟩
private theorem minor300Cell7Weight5Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (773051611/5000000000 : ℝ)≤minorWeight p (272353/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (272353/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((773051611/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight5Corner2.range
    (RatInterval.point (272353/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight5Corner3 : MinorBoxPowers := ⟨⟨(7459145440668,7462030702378),(7459145440668,7462030702378)⟩,⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(9330722504152,9333228126575),(9330722504152,9333228126575)⟩,⟨(60302855946512,60331134800091),(60321639881420,60349932448024)⟩⟩
private theorem minor300Cell7Weight5Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (773051611/5000000000 : ℝ)≤minorWeight p (272353/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (272353/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((773051611/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight5Corner3.range
    (RatInterval.point (272353/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight5 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (773051611/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight5Corner0Sound p hp) (minor300Cell7Weight5Corner1Sound p hp) (minor300Cell7Weight5Corner2Sound p hp) (minor300Cell7Weight5Corner3Sound p hp)

private def minor300Cell7Weight6Corner0 : MinorBoxPowers := ⟨⟨(9117838559115,9118949515340),(9117838559115,9118949515340)⟩,⟨(9117838559115,9118949515340),(9117838559115,9118949515340)⟩,⟨(7459145440668,7462030702378),(7459145440668,7462030702378)⟩,⟨(9390676062319,9392964601544),(9390676062319,9392964601544)⟩,⟨(48343637285521,48363518344867),(48359682830329,48379574677496)⟩⟩
private theorem minor300Cell7Weight6Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1760826419/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (272353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (272353/300000:ℚ))
  have h0 : (((1760826419/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (272353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight6Corner1 : MinorBoxPowers := ⟨⟨(9117838559115,9118949515340),(9117838559115,9118949515340)⟩,⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(7459145440668,7462030702378),(7459145440668,7462030702378)⟩,⟨(9990712133785,9990748116611),(9990712133785,9990748116611)⟩,⟨(54190855140918,54214755996794),(54208251763108,54232164833786)⟩⟩
private theorem minor300Cell7Weight6Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1760826419/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (272353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (272353/300000:ℚ))
  have h0 : (((1760826419/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (272353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight6Corner2 : MinorBoxPowers := ⟨⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(9117838559115,9118949515340),(9117838559115,9118949515340)⟩,⟨(7459145440668,7462030702378),(7459145440668,7462030702378)⟩,⟨(9990712133785,9990748116611),(9990712133785,9990748116611)⟩,⟨(54190855140918,54214755996794),(54208251763108,54232164833786)⟩⟩
private theorem minor300Cell7Weight6Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1760826419/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (272353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (272353/300000:ℚ))
  have h0 : (((1760826419/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (272353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight6Corner3 : MinorBoxPowers := ⟨⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(10936317659977,10937610794229),(10936317659977,10937610794229)⟩,⟨(7459145440668,7462030702378),(7459145440668,7462030702378)⟩,⟨(10626575544970,10629088712866),(10626575544970,10629088712866)⟩,⟨(60302855946512,60331134800091),(60321639881420,60349932448024)⟩⟩
private theorem minor300Cell7Weight6Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1760826419/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (272353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (272353/300000:ℚ))
  have h0 : (((1760826419/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (272353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight6 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1760826419/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight6Corner0Sound p hp) (minor300Cell7Weight6Corner1Sound p hp) (minor300Cell7Weight6Corner2Sound p hp) (minor300Cell7Weight6Corner3Sound p hp)

private theorem minor300Cell7Weight7First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (61447/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (61447/300000 : ℝ)
  have h2 : (⟨(61447/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61447/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(439424989/2000000000000:ℚ), (82197179027/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18647/300000:ℚ) (2197124945,2221676415)) (right:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(37190639188867/5000000000000:ℚ), (7457870624269/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (74381278377734,74578706242690)) (right:=powerIntervalFromScaled (97/50:ℚ) (74381278377734,74578706242690)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74383475502679/10000000000000:ℚ), (74660903421717/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38233106408377/5000000000000:ℚ), (19262513082803/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(40838749471/5000000000000:ℚ), (82197179027/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) (right:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(164498482869/5000000000000:ℚ), (331419025837/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76134793790917/10000000000000:ℚ), (38360527682737/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76134793790917/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight7Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((61447/300000 : ℝ)^p+(97/50 : ℝ)^p) (61447/300000 : ℝ) := by
  let v0 : ℝ := (61447/300000 : ℝ)
  have h0 : (⟨(61447/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61447/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(40838749471/5000000000000:ℚ), (82197179027/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) (right:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(37190639188867/5000000000000:ℚ), (7457870624269/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (74381278377734,74578706242690)) (right:=powerIntervalFromScaled (97/50:ℚ) (74381278377734,74578706242690)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(18615738969169/2500000000000:ℚ), (74660903421717/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38273959320611/5000000000000:ℚ), (19262513082803/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(164498482869/5000000000000:ℚ), (331419025837/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(15243299923077/2000000000000:ℚ), (38360527682737/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (15243299923077/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight7Data : MinorBoxPowers := ⟨⟨(81677498942,82197179027),(81677498942,82197179027)⟩,⟨(81677498942,82197179027),(81677498942,82197179027)⟩,⟨(74381278377734,74578706242690),(74381278377734,74578706242690)⟩,⟨(379041832318,383880549118),(379041832318,383880549118)⟩,⟨(286230817798804,286481440773557),(287504399814195,287756471279690)⟩⟩

theorem minor300Cell7Weight7 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(13411573/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight7First p hp y hy)
  have boundY : minorWeight p (61447/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (61447/300000 : ℝ) (61447/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (61447/300000 : ℝ) y,minorWeight_swap p (61447/300000 : ℝ) (61447/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(61447/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (61447/300000:ℚ)) (RatInterval.point_contains (61447/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor300Cell7Weight7Data.range (RatInterval.point (61447/300000:ℚ)) (RatInterval.point (61447/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((13411573/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight8First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(18647/300000 : ℝ)^p) (61447/300000 : ℝ) := by
  let v0 : ℝ := (18647/300000 : ℝ)
  have h0 : (⟨(18647/300000:ℚ), (18647/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18647/300000:ℚ)
  let v2 : ℝ := (61447/300000 : ℝ)
  have h2 : (⟨(61447/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61447/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(37190639188867/5000000000000:ℚ), (89463402661807/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (74381278377734,74578706242690)) (right:=powerIntervalFromScaled (103/50:ℚ) (89205153173169,89463402661807)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(439424989/2000000000000:ℚ), (444335283/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18647/300000:ℚ) (2197124945,2221676415)) (right:=powerIntervalFromScaled (18647/300000:ℚ) (2197124945,2221676415)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74383475502679/10000000000000:ℚ), (44732812169111/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38233106408377/5000000000000:ℚ), (46164262158523/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(40838749471/5000000000000:ℚ), (82197179027/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) (right:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(164498482869/5000000000000:ℚ), (331419025837/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(76134793790917/10000000000000:ℚ), (22999881837827/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (76134793790917/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight8Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((61447/300000 : ℝ)^p+(18647/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (61447/300000 : ℝ)
  have h0 : (⟨(61447/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61447/300000:ℚ)
  let v2 : ℝ := (18647/300000 : ℝ)
  have h2 : (⟨(18647/300000:ℚ), (18647/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18647/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(40838749471/5000000000000:ℚ), (82197179027/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) (right:=powerIntervalFromScaled (61447/300000:ℚ) (81677498942,82197179027)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(439424989/2000000000000:ℚ), (444335283/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18647/300000:ℚ) (2197124945,2221676415)) (right:=powerIntervalFromScaled (18647/300000:ℚ) (2197124945,2221676415)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(83874623887/10000000000000:ℚ), (42209427721/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(17244622671/2000000000000:ℚ), (87120258817/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(37190639188867/5000000000000:ℚ), (7457870624269/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (74381278377734,74578706242690)) (right:=powerIntervalFromScaled (97/50:ℚ) (74381278377734,74578706242690)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(37450973663189/1250000000000:ℚ), (300701343570527/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-75153780114293/2500000000000:ℚ), (-59904133809339/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-59904133809339/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight8Data : MinorBoxPowers := ⟨⟨(81677498942,82197179027),(81677498942,82197179027)⟩,⟨(74381278377734,74578706242690),(74381278377734,74578706242690)⟩,⟨(2197124945,2221676415),(2197124945,2221676415)⟩,⟨(3857935448439,3872204024951),(3857935448439,3872204024951)⟩,⟨(285721421253576,285971465287356),(286990917019286,287242404304606)⟩⟩

theorem minor300Cell7Weight8 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(18647/300000 : ℝ)^p) : minorWeight p x y z≤(135523757/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(18647/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight8First p hp y hy)
  have boundY : minorWeight p (61447/300000 : ℝ) y (18647/300000 : ℝ)≤minorWeight p (61447/300000 : ℝ) (97/50 : ℝ) (18647/300000 : ℝ) := by
    rw [minorWeight_swap p (61447/300000 : ℝ) y,minorWeight_swap p (61447/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(61447/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (61447/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (18647/300000:ℚ))
  have exactUpper : ((minor300Cell7Weight8Data.range (RatInterval.point (61447/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (18647/300000:ℚ))).hi:ℝ)≤
      (((135523757/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight9Corner0 : MinorBoxPowers := ⟨⟨(11005803218075,11007196661411),(11005803218075,11007196661411)⟩,⟨(11005803218075,11007196661411),(11005803218075,11007196661411)⟩,⟨(18939975689731,18955962310779),(18939975689731,18955962310779)⟩,⟨(10672373083302,10675075709956),(10672373083302,10675075709956)⟩,⟨(105278180286312,105342865621701),(105358779530236,105423535439378)⟩⟩
private theorem minor300Cell7Weight9Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (211598249/2500000000 : ℝ)≤minorWeight p (309647/300000 : ℝ) (309647/300000 : ℝ) (370447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (309647/300000:ℚ))
    (RatInterval.point_contains (309647/300000:ℚ)) (RatInterval.point_contains (370447/300000:ℚ))
  have h0 : (((211598249/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight9Corner0.range
    (RatInterval.point (309647/300000:ℚ)) (RatInterval.point (309647/300000:ℚ))
    (RatInterval.point (370447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight9Corner1 : MinorBoxPowers := ⟨⟨(11005803218075,11007196661411),(11005803218075,11007196661411)⟩,⟨(18939975689731,18955962310779),(18939975689731,18955962310779)⟩,⟨(18939975689731,18955962310779),(18939975689731,18955962310779)⟩,⟨(12832174652233,12844631927249),(12832174652233,12844631927249)⟩,⟨(141501649187097,141599516212002),(141662952276758,141760973005893)⟩⟩
private theorem minor300Cell7Weight9Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (211598249/2500000000 : ℝ)≤minorWeight p (309647/300000 : ℝ) (370447/300000 : ℝ) (370447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (309647/300000:ℚ))
    (RatInterval.point_contains (370447/300000:ℚ)) (RatInterval.point_contains (370447/300000:ℚ))
  have h0 : (((211598249/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight9Corner1.range
    (RatInterval.point (309647/300000:ℚ)) (RatInterval.point (370447/300000:ℚ))
    (RatInterval.point (370447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight9Corner2 : MinorBoxPowers := ⟨⟨(18939975689731,18955962310779),(18939975689731,18955962310779)⟩,⟨(11005803218075,11007196661411),(11005803218075,11007196661411)⟩,⟨(18939975689731,18955962310779),(18939975689731,18955962310779)⟩,⟨(12832174652233,12844631927249),(12832174652233,12844631927249)⟩,⟨(141501649187097,141599516212002),(141662952276758,141760973005893)⟩⟩
private theorem minor300Cell7Weight9Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (211598249/2500000000 : ℝ)≤minorWeight p (370447/300000 : ℝ) (309647/300000 : ℝ) (370447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (370447/300000:ℚ))
    (RatInterval.point_contains (309647/300000:ℚ)) (RatInterval.point_contains (370447/300000:ℚ))
  have h0 : (((211598249/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight9Corner2.range
    (RatInterval.point (370447/300000:ℚ)) (RatInterval.point (309647/300000:ℚ))
    (RatInterval.point (370447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight9Corner3 : MinorBoxPowers := ⟨⟨(18939975689731,18955962310779),(18939975689731,18955962310779)⟩,⟨(18939975689731,18955962310779),(18939975689731,18955962310779)⟩,⟨(18939975689731,18955962310779),(18939975689731,18955962310779)⟩,⟨(15429062029609,15455119366755),(15429062029609,15455119366755)⟩,⟨(181897508086976,182035242152288),(182153943461481,182291938710948)⟩⟩
private theorem minor300Cell7Weight9Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (211598249/2500000000 : ℝ)≤minorWeight p (370447/300000 : ℝ) (370447/300000 : ℝ) (370447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (370447/300000:ℚ))
    (RatInterval.point_contains (370447/300000:ℚ)) (RatInterval.point_contains (370447/300000:ℚ))
  have h0 : (((211598249/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight9Corner3.range
    (RatInterval.point (370447/300000:ℚ)) (RatInterval.point (370447/300000:ℚ))
    (RatInterval.point (370447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight9 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (211598249/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight9Corner0Sound p hp) (minor300Cell7Weight9Corner1Sound p hp) (minor300Cell7Weight9Corner2Sound p hp) (minor300Cell7Weight9Corner3Sound p hp)

private def minor300Cell7Weight10Corner0 : MinorBoxPowers := ⟨⟨(5249308781213,5253773898330),(5249308781213,5253773898330)⟩,⟨(8697015070609,8698616997434),(8697015070609,8698616997434)⟩,⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(7657637574895,7665562922576),(7657637574895,7665562922576)⟩,⟨(47333926440677,47353131462455),(47359095544169,47378317349711)⟩⟩
private theorem minor300Cell7Weight10Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1479076989/10000000000 : ℝ)≤minorWeight p (80851/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (80851/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1479076989/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight10Corner0.range
    (RatInterval.point (80851/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight10Corner1 : MinorBoxPowers := ⟨⟨(5249308781213,5253773898330),(5249308781213,5253773898330)⟩,⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(8403483278272,8409150660470),(8403483278272,8409150660470)⟩,⟨(56136716122520,56161992171634),(56165034856897,56190331051164)⟩⟩
private theorem minor300Cell7Weight10Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1479076989/10000000000 : ℝ)≤minorWeight p (80851/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (80851/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1479076989/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight10Corner1.range
    (RatInterval.point (80851/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight10Corner2 : MinorBoxPowers := ⟨⟨(7882137576654,7884612685604),(7882137576654,7884612685604)⟩,⟨(8697015070609,8698616997434),(8697015070609,8698616997434)⟩,⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(8793955511057,8798337235641),(8793955511057,8798337235641)⟩,⟨(55817224686209,55842273716966),(55837490173749,55862553590229)⟩⟩
private theorem minor300Cell7Weight10Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1479076989/10000000000 : ℝ)≤minorWeight p (92451/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (92451/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1479076989/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight10Corner2.range
    (RatInterval.point (92451/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight10Corner3 : MinorBoxPowers := ⟨⟨(7882137576654,7884612685604),(7882137576654,7884612685604)⟩,⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(9650477365148,9651808239448),(9650477365148,9651808239448)⟩,⟨(65191684601419,65223582699480),(65214704221256,65246619593255)⟩⟩
private theorem minor300Cell7Weight10Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1479076989/10000000000 : ℝ)≤minorWeight p (92451/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (92451/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1479076989/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight10Corner3.range
    (RatInterval.point (92451/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight10 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1479076989/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight10Corner0Sound p hp) (minor300Cell7Weight10Corner1Sound p hp) (minor300Cell7Weight10Corner2Sound p hp) (minor300Cell7Weight10Corner3Sound p hp)

private def minor300Cell7Weight11Corner0 : MinorBoxPowers := ⟨⟨(8697015070609,8698616997434),(8697015070609,8698616997434)⟩,⟨(8697015070609,8698616997434),(8697015070609,8698616997434)⟩,⟨(7882137576654,7884612685604),(7882137576654,7884612685604)⟩,⟨(9093413897166,9096764086877),(9093413897166,9096764086877)⟩,⟨(47035598515343,47054604866846),(47053245411206,47072263500871)⟩⟩
private theorem minor300Cell7Weight11Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (327699/1953125 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (92451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (92451/100000:ℚ))
  have h0 : (((327699/1953125:ℚ):ℚ):ℝ)≤(minor300Cell7Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (92451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight11Corner1 : MinorBoxPowers := ⟨⟨(8697015070609,8698616997434),(8697015070609,8698616997434)⟩,⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(7882137576654,7884612685604),(7882137576654,7884612685604)⟩,⟨(9979102677537,9979183590551),(9979102677537,9979183590551)⟩,⟨(55817224686209,55842273716966),(55837490173749,55862553590229)⟩⟩
private theorem minor300Cell7Weight11Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (327699/1953125 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (92451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (92451/100000:ℚ))
  have h0 : (((327699/1953125:ℚ):ℚ):ℝ)≤(minor300Cell7Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (92451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight11Corner2 : MinorBoxPowers := ⟨⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(8697015070609,8698616997434),(8697015070609,8698616997434)⟩,⟨(7882137576654,7884612685604),(7882137576654,7884612685604)⟩,⟨(9979102677537,9979183590551),(9979102677537,9979183590551)⟩,⟨(55817224686209,55842273716966),(55837490173749,55862553590229)⟩⟩
private theorem minor300Cell7Weight11Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (327699/1953125 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (92451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (92451/100000:ℚ))
  have h0 : (((327699/1953125:ℚ):ℚ):ℝ)≤(minor300Cell7Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (92451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight11Corner3 : MinorBoxPowers := ⟨⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(11425734482654,11427746360747),(11425734482654,11427746360747)⟩,⟨(7882137576654,7884612685604),(7882137576654,7884612685604)⟩,⟨(10947201024764,10951056597113),(10947201024764,10951056597113)⟩,⟨(65191684601419,65223582699480),(65214704221256,65246619593255)⟩⟩
private theorem minor300Cell7Weight11Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (327699/1953125 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (92451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (92451/100000:ℚ))
  have h0 : (((327699/1953125:ℚ):ℚ):ℝ)≤(minor300Cell7Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (92451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight11 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (327699/1953125 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight11Corner0Sound p hp) (minor300Cell7Weight11Corner1Sound p hp) (minor300Cell7Weight11Corner2Sound p hp) (minor300Cell7Weight11Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell7Weight12First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (23649/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (23649/100000 : ℝ)
  have h2 : (⟨(23649/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23649/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(253492613/10000000000000:ℚ), (31757412517/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3049/100000:ℚ) (253492613,257056555)) (right:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(35476358943483/5000000000000:ℚ), (71136610714697/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (70952717886966,71136610714697)) (right:=powerIntervalFromScaled (191/100:ℚ) (70952717886966,71136610714697)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70952971379579/10000000000000:ℚ), (14252728072953/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72939654578207/10000000000000:ℚ), (36772038428219/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(126299128219/10000000000000:ℚ), (31757412517/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) (right:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(254366444233/5000000000000:ℚ), (20487341963/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18106867757283/2500000000000:ℚ), (18258835991993/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18106867757283/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight12Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((23649/100000 : ℝ)^p+(191/100 : ℝ)^p) (23649/100000 : ℝ) := by
  let v0 : ℝ := (23649/100000 : ℝ)
  have h0 : (⟨(23649/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23649/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(126299128219/10000000000000:ℚ), (31757412517/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) (right:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(35476358943483/5000000000000:ℚ), (71136610714697/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (70952717886966,71136610714697)) (right:=powerIntervalFromScaled (191/100:ℚ) (70952717886966,71136610714697)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14215803403037/2000000000000:ℚ), (14252728072953/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7306922949161/1000000000000:ℚ), (36772038428219/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(254366444233/5000000000000:ℚ), (20487341963/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(14511409188507/2000000000000:ℚ), (18258835991993/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (14511409188507/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight12Data : MinorBoxPowers := ⟨⟨(126299128219,127029650068),(126299128219,127029650068)⟩,⟨(126299128219,127029650068),(126299128219,127029650068)⟩,⟨(70952717886966,71136610714697),(70952717886966,71136610714697)⟩,⟨(509975814861,515892338607),(509975814861,515892338607)⟩,⟨(265143977511934,265370837978645),(266297432121357,266525581380765)⟩⟩

theorem minor300Cell7Weight12 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(3891413/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight12First p hp y hy)
  have boundY : minorWeight p (23649/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (23649/100000 : ℝ) (23649/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (23649/100000 : ℝ) y,minorWeight_swap p (23649/100000 : ℝ) (23649/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(23649/100000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (23649/100000:ℚ)) (RatInterval.point_contains (23649/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor300Cell7Weight12Data.range (RatInterval.point (23649/100000:ℚ)) (RatInterval.point (23649/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((3891413/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight13First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3049/100000 : ℝ)^p) (23649/100000 : ℝ) := by
  let v0 : ℝ := (3049/100000 : ℝ)
  have h0 : (⟨(3049/100000:ℚ), (3049/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3049/100000:ℚ)
  let v2 : ℝ := (23649/100000 : ℝ)
  have h2 : (⟨(23649/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23649/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(35476358943483/5000000000000:ℚ), (93472431358399/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (70952717886966,71136610714697)) (right:=powerIntervalFromScaled (209/100:ℚ) (93197219240540,93472431358399)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(253492613/10000000000000:ℚ), (51411311/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3049/100000:ℚ) (253492613,257056555)) (right:=powerIntervalFromScaled (3049/100000:ℚ) (253492613,257056555)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70952971379579/10000000000000:ℚ), (46736344207477/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72939654578207/10000000000000:ℚ), (96463814444233/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(126299128219/10000000000000:ℚ), (31757412517/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) (right:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(254366444233/5000000000000:ℚ), (20487341963/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(18106867757283/2500000000000:ℚ), (95955081555767/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (18106867757283/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight13Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((23649/100000 : ℝ)^p+(3049/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (23649/100000 : ℝ)
  have h0 : (⟨(23649/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23649/100000:ℚ)
  let v2 : ℝ := (3049/100000 : ℝ)
  have h2 : (⟨(3049/100000:ℚ), (3049/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3049/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(126299128219/10000000000000:ℚ), (31757412517/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) (right:=powerIntervalFromScaled (23649/100000:ℚ) (126299128219,127029650068)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(253492613/10000000000000:ℚ), (51411311/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3049/100000:ℚ) (253492613,257056555)) (right:=powerIntervalFromScaled (3049/100000:ℚ) (253492613,257056555)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(3954769401/312500000000:ℚ), (127286706623/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(26019218843/2000000000000:ℚ), (26271976247/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(35476358943483/5000000000000:ℚ), (71136610714697/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (70952717886966,71136610714697)) (right:=powerIntervalFromScaled (191/100:ℚ) (70952717886966,71136610714697)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(285797547648699/10000000000000:ℚ), (286822814401659/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-71673179576861/2500000000000:ℚ), (-35708273470933/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-35708273470933/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight13Data : MinorBoxPowers := ⟨⟨(126299128219,127029650068),(126299128219,127029650068)⟩,⟨(70952717886966,71136610714697),(70952717886966,71136610714697)⟩,⟨(253492613,257056555),(253492613,257056555)⟩,⟨(4403532695778,4417553732278),(4403532695778,4417553732278)⟩,⟨(264360744858677,264586730940706),(265508310928536,265735578335577)⟩⟩

theorem minor300Cell7Weight13 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3049/100000 : ℝ)^p) : minorWeight p x y z≤(83551621/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3049/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight13First p hp y hy)
  have boundY : minorWeight p (23649/100000 : ℝ) y (3049/100000 : ℝ)≤minorWeight p (23649/100000 : ℝ) (191/100 : ℝ) (3049/100000 : ℝ) := by
    rw [minorWeight_swap p (23649/100000 : ℝ) y,minorWeight_swap p (23649/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(23649/100000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (23649/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (3049/100000:ℚ))
  have exactUpper : ((minor300Cell7Weight13Data.range (RatInterval.point (23649/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (3049/100000:ℚ))).hi:ℝ)≤
      (((83551621/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight14Corner0 : MinorBoxPowers := ⟨⟨(9566510143765,9567069468031),(9566510143765,9567069468031)⟩,⟨(9566510143765,9567069468031),(9566510143765,9567069468031)⟩,⟨(21191499626946,21212534015799),(21191499626946,21212534015799)⟩,⟨(9702824713293,9703959334772),(9702824713293,9703959334772)⟩,⟨(102600288282956,102662638059550),(102694421680768,102756853250255)⟩⟩
private theorem minor300Cell7Weight14Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (757028091/10000000000 : ℝ)≤minorWeight p (98549/100000 : ℝ) (98549/100000 : ℝ) (128149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (98549/100000:ℚ))
    (RatInterval.point_contains (98549/100000:ℚ)) (RatInterval.point_contains (128149/100000:ℚ))
  have h0 : (((757028091/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight14Corner0.range
    (RatInterval.point (98549/100000:ℚ)) (RatInterval.point (98549/100000:ℚ))
    (RatInterval.point (128149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight14Corner1 : MinorBoxPowers := ⟨⟨(9566510143765,9567069468031),(9566510143765,9567069468031)⟩,⟨(21191499626946,21212534015799),(21191499626946,21212534015799)⟩,⟨(21191499626946,21212534015799),(21191499626946,21212534015799)⟩,⟨(12711761375238,12723634981830),(12711761375238,12723634981830)⟩,⟨(156617907774959,156730380443303),(156832555588693,156945238489600)⟩⟩
private theorem minor300Cell7Weight14Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (757028091/10000000000 : ℝ)≤minorWeight p (98549/100000 : ℝ) (128149/100000 : ℝ) (128149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (98549/100000:ℚ))
    (RatInterval.point_contains (128149/100000:ℚ)) (RatInterval.point_contains (128149/100000:ℚ))
  have h0 : (((757028091/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight14Corner1.range
    (RatInterval.point (98549/100000:ℚ)) (RatInterval.point (128149/100000:ℚ))
    (RatInterval.point (128149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight14Corner2 : MinorBoxPowers := ⟨⟨(21191499626946,21212534015799),(21191499626946,21212534015799)⟩,⟨(9566510143765,9567069468031),(9566510143765,9567069468031)⟩,⟨(21191499626946,21212534015799),(21191499626946,21212534015799)⟩,⟨(12711761375238,12723634981830),(12711761375238,12723634981830)⟩,⟨(156617907774959,156730380443303),(156832555588693,156945238489600)⟩⟩
private theorem minor300Cell7Weight14Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (757028091/10000000000 : ℝ)≤minorWeight p (128149/100000 : ℝ) (98549/100000 : ℝ) (128149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (128149/100000:ℚ))
    (RatInterval.point_contains (98549/100000:ℚ)) (RatInterval.point_contains (128149/100000:ℚ))
  have h0 : (((757028091/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight14Corner2.range
    (RatInterval.point (128149/100000:ℚ)) (RatInterval.point (98549/100000:ℚ))
    (RatInterval.point (128149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight14Corner3 : MinorBoxPowers := ⟨⟨(21191499626946,21212534015799),(21191499626946,21212534015799)⟩,⟨(21191499626946,21212534015799),(21191499626946,21212534015799)⟩,⟨(21191499626946,21212534015799),(21191499626946,21212534015799)⟩,⟨(16651850207372,16684923404729),(16651850207372,16684923404729)⟩,⟨(219422370470193,219599265268829),(219786155330119,219963438483852)⟩⟩
private theorem minor300Cell7Weight14Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (757028091/10000000000 : ℝ)≤minorWeight p (128149/100000 : ℝ) (128149/100000 : ℝ) (128149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (128149/100000:ℚ))
    (RatInterval.point_contains (128149/100000:ℚ)) (RatInterval.point_contains (128149/100000:ℚ))
  have h0 : (((757028091/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight14Corner3.range
    (RatInterval.point (128149/100000:ℚ)) (RatInterval.point (128149/100000:ℚ))
    (RatInterval.point (128149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight14 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (757028091/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight14Corner0Sound p hp) (minor300Cell7Weight14Corner1Sound p hp) (minor300Cell7Weight14Corner2Sound p hp) (minor300Cell7Weight14Corner3Sound p hp)

private def minor300Cell7Weight15Corner0 : MinorBoxPowers := ⟨⟨(4928040297566,4932643100916),(4928040297566,4932643100916)⟩,⟨(8289410600075,8291462496501),(8289410600075,8291462496501)⟩,⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(7373329906254,7382043458496),(7373329906254,7382043458496)⟩,⟨(46635119420766,46653859852176),(46664340598329,46683100402468)⟩⟩
private theorem minor300Cell7Weight15Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1415820337/10000000000 : ℝ)≤minorWeight p (237553/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (237553/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1415820337/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight15Corner0.range
    (RatInterval.point (237553/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight15Corner1 : MinorBoxPowers := ⟨⟨(4928040297566,4932643100916),(4928040297566,4932643100916)⟩,⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(8346634076748,8352482869082),(8346634076748,8352482869082)⟩,⟨(58445245192422,58472175540298),(58479706795905,58506662021824)⟩⟩
private theorem minor300Cell7Weight15Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1415820337/10000000000 : ℝ)≤minorWeight p (237553/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (237553/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1415820337/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight15Corner1.range
    (RatInterval.point (237553/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight15Corner2 : MinorBoxPowers := ⟨⟨(8320912059100,8322930105432),(8320912059100,8322930105432)⟩,⟨(8289410600075,8291462496501),(8289410600075,8291462496501)⟩,⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(8812448125405,8816767276650),(8812448125405,8816767276650)⟩,⟨(57609226221935,57635554675744),(57632318377552,57658663414287)⟩⟩
private theorem minor300Cell7Weight15Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1415820337/10000000000 : ℝ)≤minorWeight p (282353/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (282353/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1415820337/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight15Corner2.range
    (RatInterval.point (282353/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight15Corner3 : MinorBoxPowers := ⟨⟨(8320912059100,8322930105432),(8320912059100,8322930105432)⟩,⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(9975720706691,9975814698591),(9975720706691,9975814698591)⟩,⟨(70395379798744,70431235356908),(70423067929799,70458944820544)⟩⟩
private theorem minor300Cell7Weight15Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1415820337/10000000000 : ℝ)≤minorWeight p (282353/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (282353/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1415820337/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight15Corner3.range
    (RatInterval.point (282353/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight15 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1415820337/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight15Corner0Sound p hp) (minor300Cell7Weight15Corner1Sound p hp) (minor300Cell7Weight15Corner2Sound p hp) (minor300Cell7Weight15Corner3Sound p hp)

private def minor300Cell7Weight16Corner0 : MinorBoxPowers := ⟨⟨(8289410600075,8291462496501),(8289410600075,8291462496501)⟩,⟨(8289410600075,8291462496501),(8289410600075,8291462496501)⟩,⟨(8320912059100,8322930105432),(8320912059100,8322930105432)⟩,⟨(8801078402545,8805436043216),(8801078402545,8805436043216)⟩,⟨(45871791217553,45890027288719),(45890624233297,45908872708481)⟩⟩
private theorem minor300Cell7Weight16Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (799949789/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (282353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (282353/300000:ℚ))
  have h0 : (((799949789/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (282353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight16Corner1 : MinorBoxPowers := ⟨⟨(8289410600075,8291462496501),(8289410600075,8291462496501)⟩,⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(8320912059100,8322930105432),(8320912059100,8322930105432)⟩,⟨(9962850142444,9962993867384),(9962850142444,9962993867384)⟩,⟨(57609226221935,57635554675744),(57632318377552,57658663414287)⟩⟩
private theorem minor300Cell7Weight16Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (799949789/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (282353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (282353/300000:ℚ))
  have h0 : (((799949789/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (282353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight16Corner2 : MinorBoxPowers := ⟨⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(8289410600075,8291462496501),(8289410600075,8291462496501)⟩,⟨(8320912059100,8322930105432),(8320912059100,8322930105432)⟩,⟨(9962850142444,9962993867384),(9962850142444,9962993867384)⟩,⟨(57609226221935,57635554675744),(57632318377552,57658663414287)⟩⟩
private theorem minor300Cell7Weight16Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (799949789/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (282353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (282353/300000:ℚ))
  have h0 : (((799949789/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (282353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight16Corner3 : MinorBoxPowers := ⟨⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(11929607636906,11932388461813),(11929607636906,11932388461813)⟩,⟨(8320912059100,8322930105432),(8320912059100,8322930105432)⟩,⟨(11272723612362,11277979631692),(11272723612362,11277979631692)⟩,⟨(70395379798744,70431235356908),(70423067929799,70458944820544)⟩⟩
private theorem minor300Cell7Weight16Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (799949789/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (282353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (282353/300000:ℚ))
  have h0 : (((799949789/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (282353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight16 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (799949789/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight16Corner0Sound p hp) (minor300Cell7Weight16Corner1Sound p hp) (minor300Cell7Weight16Corner2Sound p hp) (minor300Cell7Weight16Corner3Sound p hp)

private theorem minor300Cell7Weight17First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (80447/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (80447/300000 : ℝ)
  have h2 : (⟨(80447/300000:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (80447/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (46462297879/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3381582380039/500000000000:ℚ), (67802639195671/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (67631647600780,67802639195671)) (right:=powerIntervalFromScaled (47/25:ℚ) (67631647600780,67802639195671)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3381582380039/500000000000:ℚ), (67988488387187/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(69525333733601/10000000000000:ℚ), (70164120015577/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(92436657891/5000000000000:ℚ), (46462297879/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) (right:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(744669715969/10000000000000:ℚ), (749343940193/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(537312420261/78125000000:ℚ), (8677431287451/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (537312420261/78125000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight17Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((80447/300000 : ℝ)^p+(47/25 : ℝ)^p) (80447/300000 : ℝ) := by
  let v0 : ℝ := (80447/300000 : ℝ)
  have h0 : (⟨(80447/300000:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (80447/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(92436657891/5000000000000:ℚ), (46462297879/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) (right:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(3381582380039/500000000000:ℚ), (67802639195671/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (67631647600780,67802639195671)) (right:=powerIntervalFromScaled (47/25:ℚ) (67631647600780,67802639195671)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(33908260458281/5000000000000:ℚ), (67988488387187/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2788615340089/400000000000:ℚ), (70164120015577/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(744669715969/10000000000000:ℚ), (749343940193/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(4310377472627/625000000000:ℚ), (8677431287451/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4310377472627/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight17Data : MinorBoxPowers := ⟨⟨(184873315782,185849191516),(184873315782,185849191516)⟩,⟨(184873315782,185849191516),(184873315782,185849191516)⟩,⟨(67631647600780,67802639195671),(67631647600780,67802639195671)⟩,⟨(660988749025,667985381762),(660988749025,667985381762)⟩,⟨(245525045582551,245730190764129),(246568570077353,246774860254546)⟩⟩

theorem minor300Cell7Weight17 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(5441281/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight17First p hp y hy)
  have boundY : minorWeight p (80447/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (80447/300000 : ℝ) (80447/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (80447/300000 : ℝ) y,minorWeight_swap p (80447/300000 : ℝ) (80447/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(80447/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (80447/300000:ℚ)) (RatInterval.point_contains (80447/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor300Cell7Weight17Data.range (RatInterval.point (80447/300000:ℚ)) (RatInterval.point (80447/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((5441281/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight18First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (80447/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (80447/300000 : ℝ)
  have h2 : (⟨(80447/300000:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (80447/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3381582380039/500000000000:ℚ), (97600115213419/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (67631647600780,67802639195671)) (right:=powerIntervalFromScaled (53/25:ℚ) (97307202445349,97600115213419)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3381582380039/500000000000:ℚ), (97600115213421/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(69525333733601/10000000000000:ℚ), (100723318900251/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(92436657891/5000000000000:ℚ), (46462297879/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) (right:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(744669715969/10000000000000:ℚ), (749343940193/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(537312420261/78125000000:ℚ), (49989324592141/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (537312420261/78125000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight18Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((80447/300000 : ℝ)^p+(0 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (80447/300000 : ℝ)
  have h0 : (⟨(80447/300000:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (80447/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(92436657891/5000000000000:ℚ), (46462297879/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) (right:=powerIntervalFromScaled (80447/300000:ℚ) (184873315782,185849191516)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(92436657891/5000000000000:ℚ), (92924595759/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(190049768623/10000000000000:ℚ), (191796365647/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(3381582380039/500000000000:ℚ), (67802639195671/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (67631647600780,67802639195671)) (right:=powerIntervalFromScaled (47/25:ℚ) (67631647600780,67802639195671)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(272420276535941/10000000000000:ℚ), (136690120618473/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-273190191468323/10000000000000:ℚ), (-136114240085147/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-136114240085147/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight18Data : MinorBoxPowers := ⟨⟨(184873315782,185849191516),(184873315782,185849191516)⟩,⟨(67631647600780,67802639195671),(67631647600780,67802639195671)⟩,⟨(0,2),(0,2)⟩,⟨(4932055261831,4945585885556),(4932055261831,4945585885556)⟩,⟨(244411500710828,244615425345589),(245447244072793,245652303933880)⟩⟩

theorem minor300Cell7Weight18 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(202346693/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight18First p hp y hy)
  have boundY : minorWeight p (80447/300000 : ℝ) y (0 : ℝ)≤minorWeight p (80447/300000 : ℝ) (47/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (80447/300000 : ℝ) y,minorWeight_swap p (80447/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(80447/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (80447/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight18Data.range (RatInterval.point (80447/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((202346693/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight19Corner0 : MinorBoxPowers := ⟨⟨(8257989166431,8260074669798),(8257989166431,8260074669798)⟩,⟨(8257989166431,8260074669798),(8257989166431,8260074669798)⟩,⟨(23615595437165,23642418328284),(23615595437165,23642418328284)⟩,⟨(8778354554537,8782788951168),(8778354554537,8782788951168)⟩,⟨(101781880274479,101843519885744),(101913167952124,101974921371579)⟩⟩
private theorem minor300Cell7Weight19Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (339903371/5000000000 : ℝ)≤minorWeight p (281647/300000 : ℝ) (281647/300000 : ℝ) (398447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (281647/300000:ℚ))
    (RatInterval.point_contains (281647/300000:ℚ)) (RatInterval.point_contains (398447/300000:ℚ))
  have h0 : (((339903371/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight19Corner0.range
    (RatInterval.point (281647/300000:ℚ)) (RatInterval.point (281647/300000:ℚ))
    (RatInterval.point (398447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight19Corner1 : MinorBoxPowers := ⟨⟨(8257989166431,8260074669798),(8257989166431,8260074669798)⟩,⟨(23615595437165,23642418328284),(23615595437165,23642418328284)⟩,⟨(23615595437165,23642418328284),(23615595437165,23642418328284)⟩,⟨(12546324342827,12557403322800),(12546324342827,12557403322800)⟩,⟨(174840115144615,174970698655468),(175133426624012,175264305856640)⟩⟩
private theorem minor300Cell7Weight19Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (339903371/5000000000 : ℝ)≤minorWeight p (281647/300000 : ℝ) (398447/300000 : ℝ) (398447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (281647/300000:ℚ))
    (RatInterval.point_contains (398447/300000:ℚ)) (RatInterval.point_contains (398447/300000:ℚ))
  have h0 : (((339903371/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight19Corner1.range
    (RatInterval.point (281647/300000:ℚ)) (RatInterval.point (398447/300000:ℚ))
    (RatInterval.point (398447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight19Corner2 : MinorBoxPowers := ⟨⟨(23615595437165,23642418328284),(23615595437165,23642418328284)⟩,⟨(8257989166431,8260074669798),(8257989166431,8260074669798)⟩,⟨(23615595437165,23642418328284),(23615595437165,23642418328284)⟩,⟨(12546324342827,12557403322800),(12546324342827,12557403322800)⟩,⟨(174840115144615,174970698655468),(175133426624012,175264305856640)⟩⟩
private theorem minor300Cell7Weight19Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (339903371/5000000000 : ℝ)≤minorWeight p (398447/300000 : ℝ) (281647/300000 : ℝ) (398447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (398447/300000:ℚ))
    (RatInterval.point_contains (281647/300000:ℚ)) (RatInterval.point_contains (398447/300000:ℚ))
  have h0 : (((339903371/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight19Corner2.range
    (RatInterval.point (398447/300000:ℚ)) (RatInterval.point (281647/300000:ℚ))
    (RatInterval.point (398447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight19Corner3 : MinorBoxPowers := ⟨⟨(23615595437165,23642418328284),(23615595437165,23642418328284)⟩,⟨(23615595437165,23642418328284),(23615595437165,23642418328284)⟩,⟨(23615595437165,23642418328284),(23615595437165,23642418328284)⟩,⟨(17922581925933,17963318436475),(17922581925933,17963318436475)⟩,⟨(262918554722762,263142932360655),(263417375174205,263642308902797)⟩⟩
private theorem minor300Cell7Weight19Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (339903371/5000000000 : ℝ)≤minorWeight p (398447/300000 : ℝ) (398447/300000 : ℝ) (398447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (398447/300000:ℚ))
    (RatInterval.point_contains (398447/300000:ℚ)) (RatInterval.point_contains (398447/300000:ℚ))
  have h0 : (((339903371/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight19Corner3.range
    (RatInterval.point (398447/300000:ℚ)) (RatInterval.point (398447/300000:ℚ))
    (RatInterval.point (398447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight19 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (339903371/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight19Corner0Sound p hp) (minor300Cell7Weight19Corner1Sound p hp) (minor300Cell7Weight19Corner2Sound p hp) (minor300Cell7Weight19Corner3Sound p hp)

private def minor300Cell7Weight20Corner0 : MinorBoxPowers := ⟨⟨(4620222568552,4624931389815),(4620222568552,4624931389815)⟩,⟨(7894810929252,7897273279691),(7894810929252,7897273279691)⟩,⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(7094467148414,7103912643604),(7094467148414,7103912643604)⟩,⟨(46067139277029,46085504108563),(46100338724024,46118725459940)⟩⟩
private theorem minor300Cell7Weight20Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (677958451/5000000000 : ℝ)≤minorWeight p (232553/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (232553/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((677958451/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight20Corner0.range
    (RatInterval.point (232553/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight20Corner1 : MinorBoxPowers := ⟨⟨(4620222568552,4624931389815),(4620222568552,4624931389815)⟩,⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(8284666850709,8290711680720),(8284666850709,8290711680720)⟩,⟨(60938380751546,60967124409228),(60979450094191,61008223848507)⟩⟩
private theorem minor300Cell7Weight20Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (677958451/5000000000 : ℝ)≤minorWeight p (232553/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (232553/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((677958451/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight20Corner1.range
    (RatInterval.point (232553/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight20Corner2 : MinorBoxPowers := ⟨⟨(8775762593580,8777274649052),(8775762593580,8777274649052)⟩,⟨(7894810929252,7897273279691),(7894810929252,7897273279691)⟩,⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(8825801842970,8830075716104),(8825801842970,8830075716104)⟩,⟨(59573251569981,59600998970025),(59599134039433,59626900252863)⟩⟩
private theorem minor300Cell7Weight20Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (677958451/5000000000 : ℝ)≤minorWeight p (287353/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (287353/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((677958451/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight20Corner2.range
    (RatInterval.point (287353/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight20Corner3 : MinorBoxPowers := ⟨⟨(8775762593580,8777274649052),(8775762593580,8777274649052)⟩,⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(10305252267852,10306458036914),(10305252267852,10306458036914)⟩,⟨(75929075752845,75969249878619),(75961893051891,76002093110714)⟩⟩
private theorem minor300Cell7Weight20Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (677958451/5000000000 : ℝ)≤minorWeight p (287353/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (287353/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((677958451/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight20Corner3.range
    (RatInterval.point (287353/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight20 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (677958451/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight20Corner0Sound p hp) (minor300Cell7Weight20Corner1Sound p hp) (minor300Cell7Weight20Corner2Sound p hp) (minor300Cell7Weight20Corner3Sound p hp)

private def minor300Cell7Weight21Corner0 : MinorBoxPowers := ⟨⟨(7894810929252,7897273279691),(7894810929252,7897273279691)⟩,⟨(7894810929252,7897273279691),(7894810929252,7897273279691)⟩,⟨(8775762593580,8777274649052),(8775762593580,8777274649052)⟩,⟨(8513664589015,8518976152556),(8513664589015,8518976152556)⟩,⟨(44847928336264,44865493119844),(44867551778461,44885129371070)⟩⟩
private theorem minor300Cell7Weight21Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (30533757/200000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (287353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (287353/300000:ℚ))
  have h0 : (((30533757/200000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (287353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight21Corner1 : MinorBoxPowers := ⟨⟨(7894810929252,7897273279691),(7894810929252,7897273279691)⟩,⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(8775762593580,8777274649052),(8775762593580,8777274649052)⟩,⟨(9941955234007,9942179562042),(9941955234007,9942179562042)⟩,⟨(59573251569981,59600998970025),(59599134039433,59626900252863)⟩⟩
private theorem minor300Cell7Weight21Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (30533757/200000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (287353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (287353/300000:ℚ))
  have h0 : (((30533757/200000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (287353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight21Corner2 : MinorBoxPowers := ⟨⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(7894810929252,7897273279691),(7894810929252,7897273279691)⟩,⟨(8775762593580,8777274649052),(8775762593580,8777274649052)⟩,⟨(9941955234007,9942179562042),(9941955234007,9942179562042)⟩,⟨(59573251569981,59600998970025),(59599134039433,59626900252863)⟩⟩
private theorem minor300Cell7Weight21Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (30533757/200000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (287353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (287353/300000:ℚ))
  have h0 : (((30533757/200000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (287353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight21Corner3 : MinorBoxPowers := ⟨⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(12448150482553,12451752037378),(12448150482553,12451752037378)⟩,⟨(8775762593580,8777274649052),(8775762593580,8777274649052)⟩,⟨(11603147217898,11609862338547),(11603147217898,11609862338547)⟩,⟨(75929075752845,75969249878619),(75961893051891,76002093110714)⟩⟩
private theorem minor300Cell7Weight21Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (30533757/200000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (287353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (287353/300000:ℚ))
  have h0 : (((30533757/200000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (287353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight21 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (30533757/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight21Corner0Sound p hp) (minor300Cell7Weight21Corner1Sound p hp) (minor300Cell7Weight21Corner2Sound p hp) (minor300Cell7Weight21Corner3Sound p hp)

private theorem minor300Cell7Weight22First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (89947/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (89947/300000 : ℝ)
  have h2 : (⟨(89947/300000:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89947/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (130292231093/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(64416332303797/10000000000000:ℚ), (64575039502719/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (64416332303797,64575039502719)) (right:=powerIntervalFromScaled (37/20:ℚ) (64416332303797,64575039502719)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64416332303797/10000000000000:ℚ), (12967124792981/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66219989608303/10000000000000:ℚ), (33455181965891/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(129665960853/5000000000000:ℚ), (130292231093/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) (right:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1044588980631/10000000000000:ℚ), (525338275767/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65169313056769/10000000000000:ℚ), (65865774951151/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65169313056769/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight22Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((89947/300000 : ℝ)^p+(37/20 : ℝ)^p) (89947/300000 : ℝ) := by
  let v0 : ℝ := (89947/300000 : ℝ)
  have h0 : (⟨(89947/300000:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89947/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(129665960853/5000000000000:ℚ), (130292231093/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) (right:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(64416332303797/10000000000000:ℚ), (64575039502719/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (64416332303797,64575039502719)) (right:=powerIntervalFromScaled (37/20:ℚ) (64416332303797,64575039502719)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64675664225503/10000000000000:ℚ), (12967124792981/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66486582823817/10000000000000:ℚ), (33455181965891/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1044588980631/10000000000000:ℚ), (525338275767/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(65435906272283/10000000000000:ℚ), (65865774951151/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (65435906272283/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight22Data : MinorBoxPowers := ⟨⟨(259331921706,260584462186),(259331921706,260584462186)⟩,⟨(259331921706,260584462186),(259331921706,260584462186)⟩,⟨(64416332303797,64575039502719),(64416332303797,64575039502719)⟩,⟨(832243177822,840301851312),(832243177822,840301851312)⟩,⟨(227318982390872,227504342112612),(228262102522196,228448478079134)⟩⟩

theorem minor300Cell7Weight22 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(36965759/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight22First p hp y hy)
  have boundY : minorWeight p (89947/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (89947/300000 : ℝ) (89947/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (89947/300000 : ℝ) y,minorWeight_swap p (89947/300000 : ℝ) (89947/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(89947/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (89947/300000:ℚ)) (RatInterval.point_contains (89947/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor300Cell7Weight22Data.range (RatInterval.point (89947/300000:ℚ)) (RatInterval.point (89947/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((36965759/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight23First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (89947/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (89947/300000 : ℝ)
  have h2 : (⟨(89947/300000:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89947/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(64416332303797/10000000000000:ℚ), (20369642462551/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (64416332303797,64575039502719)) (right:=powerIntervalFromScaled (43/20:ℚ) (101536843117004,101848212312755)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64416332303797/10000000000000:ℚ), (101848212312757/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66219989608303/10000000000000:ℚ), (52553677553383/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(129665960853/5000000000000:ℚ), (130292231093/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) (right:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1044588980631/10000000000000:ℚ), (525338275767/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65169313056769/10000000000000:ℚ), (20812553225227/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65169313056769/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight23Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((89947/300000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (89947/300000 : ℝ)
  have h0 : (⟨(89947/300000:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (89947/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(129665960853/5000000000000:ℚ), (130292231093/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) (right:=powerIntervalFromScaled (89947/300000:ℚ) (259331921706,260584462186)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(129665960853/5000000000000:ℚ), (65146115547/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(266593215513/10000000000000:ℚ), (268923164979/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(64416332303797/10000000000000:ℚ), (64575039502719/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (64416332303797,64575039502719)) (right:=powerIntervalFromScaled (37/20:ℚ) (64416332303797,64575039502719)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(129734493259847/5000000000000:ℚ), (65091639818741/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-260099966059451/10000000000000:ℚ), (-51840012670943/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-51840012670943/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight23Data : MinorBoxPowers := ⟨⟨(259331921706,260584462186),(259331921706,260584462186)⟩,⟨(64416332303797,64575039502719),(64416332303797,64575039502719)⟩,⟨(0,2),(0,2)⟩,⟨(5443100406157,5455947679900),(5443100406157,5455947679900)⟩,⟨(225805133282444,225988864575316),(226738418195174,226923153098882)⟩⟩

theorem minor300Cell7Weight23 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(241621951/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight23First p hp y hy)
  have boundY : minorWeight p (89947/300000 : ℝ) y (0 : ℝ)≤minorWeight p (89947/300000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (89947/300000 : ℝ) y,minorWeight_swap p (89947/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(89947/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (89947/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight23Data.range (RatInterval.point (89947/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((241621951/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell7CertifiedGain0 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 0 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 0 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(252553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((77985789/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((77985789/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(252553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((77985789/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((77985789/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278691723/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(73973601/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278691723/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(73973601/400000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(252553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((77985789/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((77985789/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278691723/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(73973601/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278691723/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(73973601/400000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(252553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((77985789/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((77985789/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((975289/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(4400143/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(28147/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(28147/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((29720369/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(107269851/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(28147/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(28147/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((29720369/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(107269851/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight1 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((278691723/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(73973601/400000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((278691723/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(73973601/400000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(252553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((77985789/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((77985789/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(252553/300000:ℚ), (267353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(252553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight0 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((77985789/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((77985789/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1617179363/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(28147/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(28147/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((29720369/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(107269851/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((975289/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(4400143/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(28147/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(28147/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((29720369/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(107269851/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(28147/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(28147/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((29720369/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(107269851/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(28147/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(28147/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight3 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((29720369/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(107269851/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(28147/300000:ℚ), (51947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(28147/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(197/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(197/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight2 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((975289/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(4400143/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(323647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((38015373/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((38015373/400000000:ℚ):ℚ):ℝ)≤(38015373/400000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(323647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((38015373/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((38015373/400000000:ℚ):ℚ):ℝ)≤(38015373/400000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(323647/300000:ℚ), (356447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(323647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight4 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((38015373/400000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((38015373/400000000:ℚ):ℚ):ℝ)≤(38015373/400000000 : ℝ)).trans bound)

theorem moving300BernsteinCell7CertifiedGain1 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 1 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 1 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(247553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232994563/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232994563/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(247553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232994563/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232994563/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2122823243/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1760826419/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2122823243/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1760826419/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(247553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232994563/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232994563/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2122823243/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1760826419/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2122823243/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1760826419/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(247553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232994563/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232994563/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((7431667/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(13411573/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(18647/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(18647/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((150193779/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(135523757/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(18647/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(18647/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((150193779/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(135523757/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(97/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight6 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((2122823243/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1760826419/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((2122823243/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1760826419/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(247553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232994563/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232994563/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(247553/300000:ℚ), (272353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(247553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight5 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((232994563/1250000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((232994563/1250000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(773051611/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(18647/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(18647/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((150193779/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(135523757/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((7431667/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(13411573/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(18647/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(18647/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((150193779/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(135523757/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(18647/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(18647/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((150193779/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(135523757/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(18647/300000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(18647/300000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight8 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((150193779/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(135523757/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(18647/300000:ℚ), (61447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(18647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(97/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(97/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight7 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((7431667/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(13411573/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(309647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((211598249/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((211598249/2500000000:ℚ):ℚ):ℝ)≤(211598249/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(309647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((211598249/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((211598249/2500000000:ℚ):ℚ):ℝ)≤(211598249/2500000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(309647/300000:ℚ), (370447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(309647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight9 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((211598249/2500000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((211598249/2500000000:ℚ):ℚ):ℝ)≤(211598249/2500000000 : ℝ)).trans bound)

theorem moving300BernsteinCell7CertifiedGain2 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 2 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 2 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(80851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((356630157/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((356630157/2000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(80851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((356630157/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((356630157/2000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((80910029/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(327699/1953125 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((80910029/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(327699/1953125 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(80851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((356630157/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((356630157/2000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((80910029/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(327699/1953125 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((80910029/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(327699/1953125 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(80851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((356630157/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((356630157/2000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((673851/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(3891413/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3049/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3049/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((46297911/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(83551621/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3049/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3049/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((46297911/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(83551621/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(191/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight11 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((80910029/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(327699/1953125 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((80910029/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(327699/1953125 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(80851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((356630157/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((356630157/2000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(80851/100000:ℚ), (92451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(80851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight10 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((356630157/2000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((356630157/2000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1479076989/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3049/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3049/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((46297911/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(83551621/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((673851/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(3891413/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3049/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3049/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((46297911/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(83551621/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3049/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3049/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((46297911/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(83551621/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(3049/100000 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(3049/100000 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight13 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((46297911/2500000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(83551621/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(3049/100000:ℚ), (23649/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(3049/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(191/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(191/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight12 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((673851/312500000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(3891413/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(98549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((757028091/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((757028091/10000000000:ℚ):ℚ):ℝ)≤(757028091/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(98549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((757028091/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((757028091/10000000000:ℚ):ℚ):ℝ)≤(757028091/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(98549/100000:ℚ), (128149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(98549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight14 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((757028091/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((757028091/10000000000:ℚ):ℚ):ℝ)≤(757028091/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell7Weight24Corner0 : MinorBoxPowers := ⟨⟨(7075179968866,7078410200988),(7075179968866,7078410200988)⟩,⟨(7075179968866,7078410200988),(7075179968866,7078410200988)⟩,⟨(26218726666278,26252132259080),(26218726666278,26252132259080)⟩,⟨(7901517061984,7908733715373),(7901517061984,7908733715373)⟩,⟨(102789697727266,102852212105446),(102959248091358,103021909890401)⟩⟩
private theorem minor300Cell7Weight24Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (12254701/200000000 : ℝ)≤minorWeight p (267647/300000 : ℝ) (267647/300000 : ℝ) (412447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (267647/300000:ℚ))
    (RatInterval.point_contains (267647/300000:ℚ)) (RatInterval.point_contains (412447/300000:ℚ))
  have h0 : (((12254701/200000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight24Corner0.range
    (RatInterval.point (267647/300000:ℚ)) (RatInterval.point (267647/300000:ℚ))
    (RatInterval.point (412447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight24Corner1 : MinorBoxPowers := ⟨⟨(7075179968866,7078410200988),(7075179968866,7078410200988)⟩,⟨(26218726666278,26252132259080),(26218726666278,26252132259080)⟩,⟨(26218726666278,26252132259080),(26218726666278,26252132259080)⟩,⟨(12335912606677,12345993274604),(12335912606677,12345993274604)⟩,⟨(196518250677809,196671023073437),(196904591814224,197057765535120)⟩⟩
private theorem minor300Cell7Weight24Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (12254701/200000000 : ℝ)≤minorWeight p (267647/300000 : ℝ) (412447/300000 : ℝ) (412447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (267647/300000:ℚ))
    (RatInterval.point_contains (412447/300000:ℚ)) (RatInterval.point_contains (412447/300000:ℚ))
  have h0 : (((12254701/200000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight24Corner1.range
    (RatInterval.point (267647/300000:ℚ)) (RatInterval.point (412447/300000:ℚ))
    (RatInterval.point (412447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight24Corner2 : MinorBoxPowers := ⟨⟨(26218726666278,26252132259080),(26218726666278,26252132259080)⟩,⟨(7075179968866,7078410200988),(7075179968866,7078410200988)⟩,⟨(26218726666278,26252132259080),(26218726666278,26252132259080)⟩,⟨(12335912606677,12345993274604),(12335912606677,12345993274604)⟩,⟨(196518250677809,196671023073437),(196904591814224,197057765535120)⟩⟩
private theorem minor300Cell7Weight24Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (12254701/200000000 : ℝ)≤minorWeight p (412447/300000 : ℝ) (267647/300000 : ℝ) (412447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (412447/300000:ℚ))
    (RatInterval.point_contains (267647/300000:ℚ)) (RatInterval.point_contains (412447/300000:ℚ))
  have h0 : (((12254701/200000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight24Corner2.range
    (RatInterval.point (412447/300000:ℚ)) (RatInterval.point (267647/300000:ℚ))
    (RatInterval.point (412447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight24Corner3 : MinorBoxPowers := ⟨⟨(26218726666278,26252132259080),(26218726666278,26252132259080)⟩,⟨(26218726666278,26252132259080),(26218726666278,26252132259080)⟩,⟨(26218726666278,26252132259080),(26218726666278,26252132259080)⟩,⟨(19241353333698,19290415845567),(19241353333698,19290415845567)⟩,⟨(313075469142835,313356926949342),(313741804802092,314024035858922)⟩⟩
private theorem minor300Cell7Weight24Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (12254701/200000000 : ℝ)≤minorWeight p (412447/300000 : ℝ) (412447/300000 : ℝ) (412447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (412447/300000:ℚ))
    (RatInterval.point_contains (412447/300000:ℚ)) (RatInterval.point_contains (412447/300000:ℚ))
  have h0 : (((12254701/200000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight24Corner3.range
    (RatInterval.point (412447/300000:ℚ)) (RatInterval.point (412447/300000:ℚ))
    (RatInterval.point (412447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight24 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (12254701/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight24Corner0Sound p hp) (minor300Cell7Weight24Corner1Sound p hp) (minor300Cell7Weight24Corner2Sound p hp) (minor300Cell7Weight24Corner3Sound p hp)

private def minor300Cell7Weight25Corner0 : MinorBoxPowers := ⟨⟨(4325563523796,4330348499297),(4325563523796,4330348499297)⟩,⟨(7513001949248,7515836709189),(7513001949248,7515836709189)⟩,⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(6821043035587,6831165053197),(6821043035587,6831165053197)⟩,⟨(45627221529813,45645296703322),(45664354690762,45682454271463)⟩⟩
private theorem minor300Cell7Weight25Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (8062457/62500000 : ℝ)≤minorWeight p (75851/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (75851/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((8062457/62500000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight25Corner0.range
    (RatInterval.point (75851/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight25Corner1 : MinorBoxPowers := ⟨⟨(4325563523796,4330348499297),(4325563523796,4330348499297)⟩,⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(8217585257908,8223840286160),(8217585257908,8223840286160)⟩,⟨(63623602357562,63654328802485),(63671788726541,63702551026732)⟩⟩
private theorem minor300Cell7Weight25Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (8062457/62500000 : ℝ)≤minorWeight p (75851/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (75851/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((8062457/62500000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight25Corner1.range
    (RatInterval.point (75851/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight25Corner2 : MinorBoxPowers := ⟨⟨(9246983052165,9247938148335),(9246983052165,9247938148335)⟩,⟨(7513001949248,7515836709189),(7513001949248,7515836709189)⟩,⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(8834015938683,8838261921715),(8834015938683,8838261921715)⟩,⟨(61716129100452,61745443933538),(61744770651945,61774106568335)⟩⟩
private theorem minor300Cell7Weight25Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (8062457/62500000 : ℝ)≤minorWeight p (97451/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (97451/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((8062457/62500000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight25Corner2.range
    (RatInterval.point (97451/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight25Corner3 : MinorBoxPowers := ⟨⟨(9246983052165,9247938148335),(9246983052165,9247938148335)⟩,⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(10640125642608,10642694785404),(10640125642608,10642694785404)⟩,⟨(81808391607238,81853269347035),(81846827670374,81891736532069)⟩⟩
private theorem minor300Cell7Weight25Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (8062457/62500000 : ℝ)≤minorWeight p (97451/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (97451/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((8062457/62500000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight25Corner3.range
    (RatInterval.point (97451/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight25 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (8062457/62500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight25Corner0Sound p hp) (minor300Cell7Weight25Corner1Sound p hp) (minor300Cell7Weight25Corner2Sound p hp) (minor300Cell7Weight25Corner3Sound p hp)

private def minor300Cell7Weight26Corner0 : MinorBoxPowers := ⟨⟨(7513001949248,7515836709189),(7513001949248,7515836709189)⟩,⟨(7513001949248,7515836709189),(7513001949248,7515836709189)⟩,⟨(9246983052165,9247938148335),(9246983052165,9247938148335)⟩,⟨(8231167392049,8237380031346),(8231167392049,8237380031346)⟩,⟨(43960145284626,43977132935915),(43980180199097,43997180823457)⟩⟩
private theorem minor300Cell7Weight26Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1457836431/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (97451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (97451/100000:ℚ))
  have h0 : (((1457836431/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (97451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight26Corner1 : MinorBoxPowers := ⟨⟨(7513001949248,7515836709189),(7513001949248,7515836709189)⟩,⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(9246983052165,9247938148335),(9246983052165,9247938148335)⟩,⟨(9916418861950,9916741467473),(9916418861950,9916741467473)⟩,⟨(61716129100452,61745443933538),(61744770651945,61774106568335)⟩⟩
private theorem minor300Cell7Weight26Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1457836431/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (97451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (97451/100000:ℚ))
  have h0 : (((1457836431/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (97451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight26Corner2 : MinorBoxPowers := ⟨⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(7513001949248,7515836709189),(7513001949248,7515836709189)⟩,⟨(9246983052165,9247938148335),(9246983052165,9247938148335)⟩,⟨(9916418861950,9916741467473),(9916418861950,9916741467473)⟩,⟨(61716129100452,61745443933538),(61744770651945,61774106568335)⟩⟩
private theorem minor300Cell7Weight26Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1457836431/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (97451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (97451/100000:ℚ))
  have h0 : (((1457836431/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (97451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight26Corner3 : MinorBoxPowers := ⟨⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(12981576463974,12986052124749),(12981576463974,12986052124749)⟩,⟨(9246983052165,9247938148335),(9246983052165,9247938148335)⟩,⟨(11938475699610,11946709180115),(11938475699610,11946709180115)⟩,⟨(81808391607238,81853269347035),(81846827670374,81891736532069)⟩⟩
private theorem minor300Cell7Weight26Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1457836431/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (97451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (97451/100000:ℚ))
  have h0 : (((1457836431/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (97451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight26 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1457836431/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight26Corner0Sound p hp) (minor300Cell7Weight26Corner1Sound p hp) (minor300Cell7Weight26Corner2Sound p hp) (minor300Cell7Weight26Corner3Sound p hp)

private theorem minor300Cell7Weight27First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (33149/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (33149/100000 : ℝ)
  have h2 : (⟨(33149/100000:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33149/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (35317053809/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(61305037555839/10000000000000:ℚ), (61452060347529/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (61305037555839,61452060347529)) (right:=powerIntervalFromScaled (91/50:ℚ) (61305037555839,61452060347529)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61305037555839/10000000000000:ℚ), (61805230885619/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31510789303701/5000000000000:ℚ), (63782998273959/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(351614153819/10000000000000:ℚ), (35317053809/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) (right:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(708150905791/5000000000000:ℚ), (1423983609579/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(61597594997823/10000000000000:ℚ), (62366696462377/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (61597594997823/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight27Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((33149/100000 : ℝ)^p+(91/50 : ℝ)^p) (33149/100000 : ℝ) := by
  let v0 : ℝ := (33149/100000 : ℝ)
  have h0 : (⟨(33149/100000:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33149/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(351614153819/10000000000000:ℚ), (35317053809/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) (right:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(61305037555839/10000000000000:ℚ), (61452060347529/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (61305037555839,61452060347529)) (right:=powerIntervalFromScaled (91/50:ℚ) (61305037555839,61452060347529)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(30828325854829/5000000000000:ℚ), (61805230885619/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7922879744691/1250000000000:ℚ), (63782998273959/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(708150905791/5000000000000:ℚ), (1423983609579/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(61959054347949/10000000000000:ℚ), (62366696462377/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (61959054347949/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight27Data : MinorBoxPowers := ⟨⟨(351614153819,353170538090),(351614153819,353170538090)⟩,⟨(351614153819,353170538090),(351614153819,353170538090)⟩,⟨(61305037555839,61452060347529),(61305037555839,61452060347529)⟩,⟨(1023884505705,1032968807807),(1023884505705,1032968807807)⟩,⟨(210470828685105,210638217643781),(211322415600438,211490704662840)⟩⟩

theorem minor300Cell7Weight27 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(24539477/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight27First p hp y hy)
  have boundY : minorWeight p (33149/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (33149/100000 : ℝ) (33149/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (33149/100000 : ℝ) y,minorWeight_swap p (33149/100000 : ℝ) (33149/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(33149/100000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (33149/100000:ℚ)) (RatInterval.point_contains (33149/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor300Cell7Weight27Data.range (RatInterval.point (33149/100000:ℚ)) (RatInterval.point (33149/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((24539477/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight28First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (33149/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (33149/100000 : ℝ)
  have h2 : (⟨(33149/100000:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33149/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(61305037555839/10000000000000:ℚ), (106218481538641/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (61305037555839,61452060347529)) (right:=powerIntervalFromScaled (109/50:ℚ) (105887882274661,106218481538641)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61305037555839/10000000000000:ℚ), (106218481538643/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31510789303701/5000000000000:ℚ), (2740436823697/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(351614153819/10000000000000:ℚ), (35317053809/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) (right:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(708150905791/5000000000000:ℚ), (1423983609579/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(61597594997823/10000000000000:ℚ), (54100585568149/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (61597594997823/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight28Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((33149/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (33149/100000 : ℝ)
  have h0 : (⟨(33149/100000:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33149/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(351614153819/10000000000000:ℚ), (35317053809/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) (right:=powerIntervalFromScaled (33149/100000:ℚ) (351614153819,353170538090)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(351614153819/10000000000000:ℚ), (88292634523/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(2891674801/80000000000:ℚ), (364471995311/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(61305037555839/10000000000000:ℚ), (61452060347529/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (61305037555839,61452060347529)) (right:=powerIntervalFromScaled (91/50:ℚ) (61305037555839,61452060347529)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(246936691274919/10000000000000:ℚ), (247774707321237/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-30926655996389/1250000000000:ℚ), (-30821527409951/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-30821527409951/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight28Data : MinorBoxPowers := ⟨⟨(351614153819,353170538090),(351614153819,353170538090)⟩,⟨(61305037555839,61452060347529),(61305037555839,61452060347529)⟩,⟨(0,2),(0,2)⟩,⟨(5936345343882,5948356521858),(5936345343882,5948356521858)⟩,⟨(208481832766552,208647122924034),(209321384862634,209487560319036)⟩⟩

theorem minor300Cell7Weight28 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(14265887/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight28First p hp y hy)
  have boundY : minorWeight p (33149/100000 : ℝ) y (0 : ℝ)≤minorWeight p (33149/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (33149/100000 : ℝ) y,minorWeight_swap p (33149/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(33149/100000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (33149/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight28Data.range (RatInterval.point (33149/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((14265887/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight29Corner0 : MinorBoxPowers := ⟨⟨(6011639056261,6015676359806),(6011639056261,6015676359806)⟩,⟨(6011639056261,6015676359806),(6011639056261,6015676359806)⟩,⟨(29007363224830,29048200153605),(29007363224830,29048200153605)⟩,⟨(7072156996997,7081659241519),(7072156996997,7081659241519)⟩,⟨(105617768005112,105682750796895),(105828080214420,105893247368839)⟩⟩
private theorem minor300Cell7Weight29Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (542437329/10000000000 : ℝ)≤minorWeight p (84549/100000 : ℝ) (84549/100000 : ℝ) (142149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (84549/100000:ℚ))
    (RatInterval.point_contains (84549/100000:ℚ)) (RatInterval.point_contains (142149/100000:ℚ))
  have h0 : (((542437329/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight29Corner0.range
    (RatInterval.point (84549/100000:ℚ)) (RatInterval.point (84549/100000:ℚ))
    (RatInterval.point (142149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight29Corner1 : MinorBoxPowers := ⟨⟨(6011639056261,6015676359806),(6011639056261,6015676359806)⟩,⟨(29007363224830,29048200153605),(29007363224830,29048200153605)⟩,⟨(29007363224830,29048200153605),(29007363224830,29048200153605)⟩,⟨(12080590082945,12089478222939),(12080590082945,12089478222939)⟩,⟨(222032674427249,222212359306009),(222529199554823,222709416065558)⟩⟩
private theorem minor300Cell7Weight29Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (542437329/10000000000 : ℝ)≤minorWeight p (84549/100000 : ℝ) (142149/100000 : ℝ) (142149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (84549/100000:ℚ))
    (RatInterval.point_contains (142149/100000:ℚ)) (RatInterval.point_contains (142149/100000:ℚ))
  have h0 : (((542437329/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight29Corner1.range
    (RatInterval.point (84549/100000:ℚ)) (RatInterval.point (142149/100000:ℚ))
    (RatInterval.point (142149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight29Corner2 : MinorBoxPowers := ⟨⟨(29007363224830,29048200153605),(29007363224830,29048200153605)⟩,⟨(6011639056261,6015676359806),(6011639056261,6015676359806)⟩,⟨(29007363224830,29048200153605),(29007363224830,29048200153605)⟩,⟨(12080590082945,12089478222939),(12080590082945,12089478222939)⟩,⟨(222032674427249,222212359306009),(222529199554823,222709416065558)⟩⟩
private theorem minor300Cell7Weight29Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (542437329/10000000000 : ℝ)≤minorWeight p (142149/100000 : ℝ) (84549/100000 : ℝ) (142149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (142149/100000:ℚ))
    (RatInterval.point_contains (84549/100000:ℚ)) (RatInterval.point_contains (142149/100000:ℚ))
  have h0 : (((542437329/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight29Corner2.range
    (RatInterval.point (142149/100000:ℚ)) (RatInterval.point (84549/100000:ℚ))
    (RatInterval.point (142149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight29Corner3 : MinorBoxPowers := ⟨⟨(29007363224830,29048200153605),(29007363224830,29048200153605)⟩,⟨(29007363224830,29048200153605),(29007363224830,29048200153605)⟩,⟨(29007363224830,29048200153605),(29007363224830,29048200153605)⟩,⟨(20608257440089,20666323409524),(20608257440089,20666323409524)⟩,⟨(370634156280602,370983696703425),(371505814275360,371856404671531)⟩⟩
private theorem minor300Cell7Weight29Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (542437329/10000000000 : ℝ)≤minorWeight p (142149/100000 : ℝ) (142149/100000 : ℝ) (142149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (142149/100000:ℚ))
    (RatInterval.point_contains (142149/100000:ℚ)) (RatInterval.point_contains (142149/100000:ℚ))
  have h0 : (((542437329/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight29Corner3.range
    (RatInterval.point (142149/100000:ℚ)) (RatInterval.point (142149/100000:ℚ))
    (RatInterval.point (142149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight29 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (542437329/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight29Corner0Sound p hp) (minor300Cell7Weight29Corner1Sound p hp) (minor300Cell7Weight29Corner2Sound p hp) (minor300Cell7Weight29Corner3Sound p hp)

private def minor300Cell7Weight30Corner0 : MinorBoxPowers := ⟨⟨(4043771293829,4048604338350),(4043771293829,4048604338350)⟩,⟨(7143769662259,7146940243717),(7143769662259,7146940243717)⟩,⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(6553051197117,6563795171044),(6553051197117,6563795171044)⟩,⟨(45313024950581,45330893922835),(45354075809781,45371971690714)⟩⟩
private theorem minor300Cell7Weight30Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (611538679/5000000000 : ℝ)≤minorWeight p (222553/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (222553/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((611538679/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight30Corner0.range
    (RatInterval.point (222553/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight30Corner1 : MinorBoxPowers := ⟨⟨(4043771293829,4048604338350),(4043771293829,4048604338350)⟩,⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(8145393307818,8151872183166),(8145393307818,8151872183166)⟩,⟨(66508740434584,66541630242356),(66564599612094,66597531631924)⟩⟩
private theorem minor300Cell7Weight30Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (611538679/5000000000 : ℝ)≤minorWeight p (222553/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (222553/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((611538679/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight30Corner1.range
    (RatInterval.point (222553/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight30Corner2 : MinorBoxPowers := ⟨⟨(9734867470618,9735212577378),(9734867470618,9735212577378)⟩,⟨(7143769662259,7146940243717),(7143769662259,7146940243717)⟩,⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(8837089967412,8841325505313),(8837089967412,8841325505313)⟩,⟨(64045121300616,64076161718104),(64076495138132,64107558953759)⟩⟩
private theorem minor300Cell7Weight30Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (611538679/5000000000 : ℝ)≤minorWeight p (297353/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (297353/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((611538679/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight30Corner2.range
    (RatInterval.point (297353/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight30Corner3 : MinorBoxPowers := ⟨⟨(9734867470618,9735212577378),(9734867470618,9735212577378)⟩,⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(10980439451708,10984436305463),(10980439451708,10984436305463)⟩,⟨(88049439350833,88099430763998),(88094013845239,88144042206619)⟩⟩
private theorem minor300Cell7Weight30Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (611538679/5000000000 : ℝ)≤minorWeight p (297353/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (297353/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((611538679/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight30Corner3.range
    (RatInterval.point (297353/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight30 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (611538679/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight30Corner0Sound p hp) (minor300Cell7Weight30Corner1Sound p hp) (minor300Cell7Weight30Corner2Sound p hp) (minor300Cell7Weight30Corner3Sound p hp)

private def minor300Cell7Weight31Corner0 : MinorBoxPowers := ⟨⟨(7143769662259,7146940243717),(7143769662259,7146940243717)⟩,⟨(7143769662259,7146940243717),(7143769662259,7146940243717)⟩,⟨(9734867470618,9735212577378),(9734867470618,9735212577378)⟩,⟨(7953581669644,7960643228405),(7953581669644,7960643228405)⟩,⟨(43205004252785,43221504680916),(43225085611535,43241598951985)⟩⟩
private theorem minor300Cell7Weight31Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1393028111/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (297353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (297353/300000:ℚ))
  have h0 : (((1393028111/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (297353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight31Corner1 : MinorBoxPowers := ⟨⟨(7143769662259,7146940243717),(7143769662259,7146940243717)⟩,⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(9734867470618,9735212577378),(9734867470618,9735212577378)⟩,⟨(9886242142226,9886680556398),(9886242142226,9886680556398)⟩,⟨(64045121300616,64076161718104),(64076495138132,64107558953759)⟩⟩
private theorem minor300Cell7Weight31Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1393028111/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (297353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (297353/300000:ℚ))
  have h0 : (((1393028111/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (297353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight31Corner2 : MinorBoxPowers := ⟨⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(7143769662259,7146940243717),(7143769662259,7146940243717)⟩,⟨(9734867470618,9735212577378),(9734867470618,9735212577378)⟩,⟨(9886242142226,9886680556398),(9886242142226,9886680556398)⟩,⟨(64045121300616,64076161718104),(64076495138132,64107558953759)⟩⟩
private theorem minor300Cell7Weight31Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1393028111/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (297353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (297353/300000:ℚ))
  have h0 : (((1393028111/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (297353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight31Corner3 : MinorBoxPowers := ⟨⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(13530099108960,13535503857280),(13530099108960,13535503857280)⟩,⟨(9734867470618,9735212577378),(9734867470618,9735212577378)⟩,⟨(12278712865245,12288524560927),(12278712865245,12288524560927)⟩,⟨(88049439350833,88099430763998),(88094013845239,88144042206619)⟩⟩
private theorem minor300Cell7Weight31Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1393028111/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (297353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (297353/300000:ℚ))
  have h0 : (((1393028111/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (297353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight31 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1393028111/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight31Corner0Sound p hp) (minor300Cell7Weight31Corner1Sound p hp) (minor300Cell7Weight31Corner2Sound p hp) (minor300Cell7Weight31Corner3Sound p hp)

private theorem minor300Cell7Weight32First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (108947/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (108947/300000 : ℝ)
  have h2 : (⟨(108947/300000:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (108947/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (465548247409/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(29148014852073/5000000000000:ℚ), (14607987837601/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (58296029704146,58431951350404)) (right:=powerIntervalFromScaled (179/100:ℚ) (58296029704146,58431951350404)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29148014852073/5000000000000:ℚ), (58897499597813/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29964159267931/5000000000000:ℚ), (3798888724059/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(463665809213/10000000000000:ℚ), (465548247409/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) (right:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1867645879509/10000000000000:ℚ), (938545266777/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14512807000577/2500000000000:ℚ), (11782914741087/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14512807000577/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight32Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((108947/300000 : ℝ)^p+(179/100 : ℝ)^p) (108947/300000 : ℝ) := by
  let v0 : ℝ := (108947/300000 : ℝ)
  have h0 : (⟨(108947/300000:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (108947/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(463665809213/10000000000000:ℚ), (465548247409/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) (right:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(29148014852073/5000000000000:ℚ), (14607987837601/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (58296029704146,58431951350404)) (right:=powerIntervalFromScaled (179/100:ℚ) (58296029704146,58431951350404)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58759695513359/10000000000000:ℚ), (58897499597813/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60404966987733/10000000000000:ℚ), (3798888724059/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1867645879509/10000000000000:ℚ), (938545266777/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(58527876454179/10000000000000:ℚ), (11782914741087/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (58527876454179/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight32Data : MinorBoxPowers := ⟨⟨(463665809213,465548247409),(463665809213,465548247409)⟩,⟨(463665809213,465548247409),(463665809213,465548247409)⟩,⟨(58296029704146,58431951350404),(58296029704146,58431951350404)⟩,⟨(1236044366750,1246101180618),(1236044366750,1246101180618)⟩,⟨(194925882761272,195077003127700),(195694172370788,195846089389856)⟩⟩

theorem minor300Cell7Weight32 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(63926923/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight32First p hp y hy)
  have boundY : minorWeight p (108947/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (108947/300000 : ℝ) (108947/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (108947/300000 : ℝ) y,minorWeight_swap p (108947/300000 : ℝ) (108947/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(108947/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (108947/300000:ℚ)) (RatInterval.point_contains (108947/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor300Cell7Weight32Data.range (RatInterval.point (108947/300000:ℚ)) (RatInterval.point (108947/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((63926923/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight33First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (108947/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (108947/300000 : ℝ)
  have h2 : (⟨(108947/300000:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (108947/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(29148014852073/5000000000000:ℚ), (22142536511779/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (58296029704146,58431951350404)) (right:=powerIntervalFromScaled (221/100:ℚ) (110362061617861,110712682558895)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29148014852073/5000000000000:ℚ), (110712682558897/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29964159267931/5000000000000:ℚ), (57127744200391/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(463665809213/10000000000000:ℚ), (465548247409/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) (right:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1867645879509/10000000000000:ℚ), (938545266777/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14512807000577/2500000000000:ℚ), (112387842521273/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14512807000577/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight33Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((108947/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (108947/300000 : ℝ)
  have h0 : (⟨(108947/300000:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (108947/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(463665809213/10000000000000:ℚ), (465548247409/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) (right:=powerIntervalFromScaled (108947/300000:ℚ) (463665809213,465548247409)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(463665809213/10000000000000:ℚ), (465548247411/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(47664845187/1000000000000:ℚ), (480445791329/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(29148014852073/5000000000000:ℚ), (14607987837601/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (58296029704146,58431951350404)) (right:=powerIntervalFromScaled (179/100:ℚ) (58296029704146,58431951350404)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(2348164076483/100000000000:ℚ), (235597627844829/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-235120979392959/10000000000000:ℚ), (-234335961856971/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-234335961856971/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight33Data : MinorBoxPowers := ⟨⟨(463665809213,465548247409),(463665809213,465548247409)⟩,⟨(58296029704146,58431951350404),(58296029704146,58431951350404)⟩,⟨(0,2),(0,2)⟩,⟨(6411525262504,6422580695440),(6411525262504,6422580695440)⟩,⟨(192384373932323,192532864617931),(193138327142537,193287597028364)⟩⟩

theorem minor300Cell7Weight33 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(333841079/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight33First p hp y hy)
  have boundY : minorWeight p (108947/300000 : ℝ) y (0 : ℝ)≤minorWeight p (108947/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (108947/300000 : ℝ) y,minorWeight_swap p (108947/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(108947/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (108947/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight33Data.range (RatInterval.point (108947/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((333841079/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight34Corner0 : MinorBoxPowers := ⟨⟨(5060933719814,5065482819078),(5060933719814,5065482819078)⟩,⟨(5060933719814,5065482819078),(5060933719814,5065482819078)⟩,⟨(31987981177776,32037153450534),(31987981177776,32037153450534)⟩,⟨(6290111318885,6301424330504),(6290111318885,6301424330504)⟩,⟨(110297084123093,110366194332973),(110552049522054,110621386135428)⟩⟩
private theorem minor300Cell7Weight34Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (58286833/1250000000 : ℝ)≤minorWeight p (239647/300000 : ℝ) (239647/300000 : ℝ) (440447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (239647/300000:ℚ))
    (RatInterval.point_contains (239647/300000:ℚ)) (RatInterval.point_contains (440447/300000:ℚ))
  have h0 : (((58286833/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight34Corner0.range
    (RatInterval.point (239647/300000:ℚ)) (RatInterval.point (239647/300000:ℚ))
    (RatInterval.point (440447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight34Corner1 : MinorBoxPowers := ⟨⟨(5060933719814,5065482819078),(5060933719814,5065482819078)⟩,⟨(31987981177776,32037153450534),(31987981177776,32037153450534)⟩,⟨(31987981177776,32037153450534),(31987981177776,32037153450534)⟩,⟨(11780436740265,11787949973007),(11780436740265,11787949973007)⟩,⟨(251799635865617,252011683060428),(252426582036388,252639321129737)⟩⟩
private theorem minor300Cell7Weight34Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (58286833/1250000000 : ℝ)≤minorWeight p (239647/300000 : ℝ) (440447/300000 : ℝ) (440447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (239647/300000:ℚ))
    (RatInterval.point_contains (440447/300000:ℚ)) (RatInterval.point_contains (440447/300000:ℚ))
  have h0 : (((58286833/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight34Corner1.range
    (RatInterval.point (239647/300000:ℚ)) (RatInterval.point (440447/300000:ℚ))
    (RatInterval.point (440447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight34Corner2 : MinorBoxPowers := ⟨⟨(31987981177776,32037153450534),(31987981177776,32037153450534)⟩,⟨(5060933719814,5065482819078),(5060933719814,5065482819078)⟩,⟨(31987981177776,32037153450534),(31987981177776,32037153450534)⟩,⟨(11780436740265,11787949973007),(11780436740265,11787949973007)⟩,⟨(251799635865617,252011683060428),(252426582036388,252639321129737)⟩⟩
private theorem minor300Cell7Weight34Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (58286833/1250000000 : ℝ)≤minorWeight p (440447/300000 : ℝ) (239647/300000 : ℝ) (440447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (440447/300000:ℚ))
    (RatInterval.point_contains (239647/300000:ℚ)) (RatInterval.point_contains (440447/300000:ℚ))
  have h0 : (((58286833/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight34Corner2.range
    (RatInterval.point (440447/300000:ℚ)) (RatInterval.point (239647/300000:ℚ))
    (RatInterval.point (440447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight34Corner3 : MinorBoxPowers := ⟨⟨(31987981177776,32037153450534),(31987981177776,32037153450534)⟩,⟨(31987981177776,32037153450534),(31987981177776,32037153450534)⟩,⟨(31987981177776,32037153450534),(31987981177776,32037153450534)⟩,⟨(22023384319578,22091145533282),(22023384319578,22091145533282)⟩,⟨(436389210599530,436819378368696),(437509891877531,437941457433880)⟩⟩
private theorem minor300Cell7Weight34Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (58286833/1250000000 : ℝ)≤minorWeight p (440447/300000 : ℝ) (440447/300000 : ℝ) (440447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (440447/300000:ℚ))
    (RatInterval.point_contains (440447/300000:ℚ)) (RatInterval.point_contains (440447/300000:ℚ))
  have h0 : (((58286833/1250000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight34Corner3.range
    (RatInterval.point (440447/300000:ℚ)) (RatInterval.point (440447/300000:ℚ))
    (RatInterval.point (440447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight34 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (58286833/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight34Corner0Sound p hp) (minor300Cell7Weight34Corner1Sound p hp) (minor300Cell7Weight34Corner2Sound p hp) (minor300Cell7Weight34Corner3Sound p hp)

private def minor300Cell7Weight35Corner0 : MinorBoxPowers := ⟨⟨(3774554214369,3779408994411),(3774554214369,3779408994411)⟩,⟨(6786900183336,6790371440078),(6786900183336,6790371440078)⟩,⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(6290485153900,6301797386253),(6290485153900,6301797386253)⟩,⟨(45122625606258,45140369899583),(45167606103594,45185379832542)⟩⟩
private theorem minor300Cell7Weight35Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1157522719/10000000000 : ℝ)≤minorWeight p (217553/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (217553/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1157522719/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight35Corner0.range
    (RatInterval.point (217553/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight35Corner1 : MinorBoxPowers := ⟨⟨(3774554214369,3779408994411),(3774554214369,3779408994411)⟩,⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(8068095374543,8074811187806),(8068095374543,8074811187806)⟩,⟨(69601968574382,69637214054114),(69666105009315,69701399718153)⟩⟩
private theorem minor300Cell7Weight35Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1157522719/10000000000 : ℝ)≤minorWeight p (217553/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (217553/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1157522719/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight35Corner1.range
    (RatInterval.point (217553/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight35Corner2 : MinorBoxPowers := ⟨⟨(10239390050147,10239710045685),(10239390050147,10239710045685)⟩,⟨(6786900183336,6790371440078),(6786900183336,6790371440078)⟩,⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(8835023762741,8839266321780),(8835023762741,8839266321780)⟩,⟨(66566779033531,66599712700570),(66603148204373,66636109362015)⟩⟩
private theorem minor300Cell7Weight35Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1157522719/10000000000 : ℝ)≤minorWeight p (302353/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (302353/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1157522719/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight35Corner2.range
    (RatInterval.point (302353/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight35Corner3 : MinorBoxPowers := ⟨⟨(10239390050147,10239710045685),(10239390050147,10239710045685)⟩,⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(11326198259371,11331687876249),(11326198259371,11331687876249)⟩,⟨(94667515432035,94723055576116),(94721412162476,94776998002557)⟩⟩
private theorem minor300Cell7Weight35Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1157522719/10000000000 : ℝ)≤minorWeight p (302353/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (302353/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1157522719/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight35Corner3.range
    (RatInterval.point (302353/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight35 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1157522719/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight35Corner0Sound p hp) (minor300Cell7Weight35Corner1Sound p hp) (minor300Cell7Weight35Corner2Sound p hp) (minor300Cell7Weight35Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell7CertifiedGain3 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 3 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 3 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(237553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((170688961/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((170688961/1000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(237553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((170688961/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((170688961/1000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((964406251/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(799949789/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((964406251/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(799949789/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(237553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((170688961/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((170688961/1000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((964406251/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(799949789/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((964406251/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(799949789/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(237553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((170688961/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((170688961/1000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(47/25 : ℝ) := by norm_num
    have hPow : 0<(47/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((30151413/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(5441281/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28031261/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(202346693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28031261/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(202346693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(47/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight16 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((964406251/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(799949789/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((964406251/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(799949789/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(237553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((170688961/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((170688961/1000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(237553/300000:ℚ), (282353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(237553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight15 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((170688961/1000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((170688961/1000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1415820337/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28031261/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(202346693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(47/25 : ℝ) := by norm_num
    have hPow : 0<(47/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((30151413/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(5441281/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((28031261/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(202346693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((28031261/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(202346693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(47/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight18 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((28031261/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(202346693/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (80447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(47/25 : ℝ) := by norm_num
    have hPow : 0<(47/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(47/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(47/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight17 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((30151413/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(5441281/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(281647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((339903371/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((339903371/5000000000:ℚ):ℚ):ℝ)≤(339903371/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(281647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((339903371/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((339903371/5000000000:ℚ):ℚ):ℝ)≤(339903371/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(281647/300000:ℚ), (398447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(281647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight19 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((339903371/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((339903371/5000000000:ℚ):ℚ):ℝ)≤(339903371/5000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell7CertifiedGain4 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 4 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 4 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(232553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((817335509/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((817335509/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(232553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((817335509/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((817335509/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((460137413/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(30533757/200000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((460137413/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(30533757/200000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(232553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((817335509/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((817335509/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((460137413/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(30533757/200000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((460137413/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(30533757/200000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(232553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((817335509/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((817335509/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(37/20 : ℝ) := by norm_num
    have hPow : 0<(37/20 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(37/20 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(37/20 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((40967187/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(36965759/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((267776769/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(241621951/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((267776769/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(241621951/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(37/40 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight21 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((460137413/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(30533757/200000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((460137413/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(30533757/200000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(232553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((817335509/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((817335509/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(232553/300000:ℚ), (287353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(232553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight20 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((817335509/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((817335509/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(677958451/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((267776769/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(241621951/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(37/20 : ℝ) := by norm_num
    have hPow : 0<(37/20 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(37/20 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(37/20 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((40967187/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(36965759/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((267776769/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(241621951/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((267776769/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(241621951/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(37/20 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight23 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((267776769/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(241621951/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (89947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(37/20 : ℝ) := by norm_num
    have hPow : 0<(37/20 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(37/20 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(37/20 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight22 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((40967187/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(36965759/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(267647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((12254701/200000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((12254701/200000000:ℚ):ℚ):ℝ)≤(12254701/200000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(267647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((12254701/200000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((12254701/200000000:ℚ):ℚ):ℝ)≤(12254701/200000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(267647/300000:ℚ), (412447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(267647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight24 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((12254701/200000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((12254701/200000000:ℚ):ℚ):ℝ)≤(12254701/200000000 : ℝ)).trans bound)

theorem moving300BernsteinCell7CertifiedGain5 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1/2:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 5 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 5 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(75851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388798599/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388798599/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(75851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388798599/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388798599/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1757543519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1457836431/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1757543519/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1457836431/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(75851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388798599/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388798599/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1757543519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1457836431/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1757543519/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1457836431/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(75851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388798599/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388798599/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(91/50 : ℝ) := by norm_num
    have hPow : 0<(91/50 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(91/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(91/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((54391597/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(24539477/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((31620249/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(14265887/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((31620249/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(14265887/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(91/100 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight26 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1757543519/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1457836431/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1757543519/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1457836431/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(75851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388798599/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388798599/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(75851/100000:ℚ), (97451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(75851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight25 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((388798599/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((388798599/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(8062457/62500000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((31620249/1000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(14265887/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(91/50 : ℝ) := by norm_num
    have hPow : 0<(91/50 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(91/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(91/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((54391597/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(24539477/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((31620249/1000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(14265887/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((31620249/1000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(14265887/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(91/50 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight28 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((31620249/1000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(14265887/500000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (33149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(91/50 : ℝ) := by norm_num
    have hPow : 0<(91/50 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(91/50 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(91/50 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight27 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((54391597/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(24539477/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(84549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((542437329/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((542437329/10000000000:ℚ):ℚ):ℝ)≤(542437329/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(84549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((542437329/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((542437329/10000000000:ℚ):ℚ):ℝ)≤(542437329/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(84549/100000:ℚ), (142149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(84549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight29 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((542437329/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((542437329/10000000000:ℚ):ℚ):ℝ)≤(542437329/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private def minor300Cell7Weight36Corner0 : MinorBoxPowers := ⟨⟨(6786900183336,6790371440078),(6786900183336,6790371440078)⟩,⟨(6786900183336,6790371440078),(6786900183336,6790371440078)⟩,⟨(10239390050147,10239710045685),(10239390050147,10239710045685)⟩,⟨(7680902199839,7688761222734),(7680902199839,7688761222734)⟩,⟨(42578542271462,42594641113998),(42600227072107,42616339775405)⟩⟩
private theorem minor300Cell7Weight36Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (332988561/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (302353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (302353/300000:ℚ))
  have h0 : (((332988561/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (302353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight36Corner1 : MinorBoxPowers := ⟨⟨(6786900183336,6790371440078),(6786900183336,6790371440078)⟩,⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(10239390050147,10239710045685),(10239390050147,10239710045685)⟩,⟨(9851426399508,9851997983486),(9851426399508,9851997983486)⟩,⟨(66566779033531,66599712700570),(66603148204373,66636109362015)⟩⟩
private theorem minor300Cell7Weight36Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (332988561/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (302353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (302353/300000:ℚ))
  have h0 : (((332988561/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (302353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight36Corner2 : MinorBoxPowers := ⟨⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(6786900183336,6790371440078),(6786900183336,6790371440078)⟩,⟨(10239390050147,10239710045685),(10239390050147,10239710045685)⟩,⟨(9851426399508,9851997983486),(9851426399508,9851997983486)⟩,⟨(66566779033531,66599712700570),(66603148204373,66636109362015)⟩⟩
private theorem minor300Cell7Weight36Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (332988561/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (302353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (302353/300000:ℚ))
  have h0 : (((332988561/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (302353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight36Corner3 : MinorBoxPowers := ⟨⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(14093932027603,14100322463085),(14093932027603,14100322463085)⟩,⟨(10239390050147,10239710045685),(10239390050147,10239710045685)⟩,⟨(12623862473399,12635312829133),(12623862473399,12635312829133)⟩,⟨(94667515432035,94723055576116),(94721412162476,94776998002557)⟩⟩
private theorem minor300Cell7Weight36Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (332988561/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (302353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (302353/300000:ℚ))
  have h0 : (((332988561/2500000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (302353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight36 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (332988561/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight36Corner0Sound p hp) (minor300Cell7Weight36Corner1Sound p hp) (minor300Cell7Weight36Corner2Sound p hp) (minor300Cell7Weight36Corner3Sound p hp)

private theorem minor300Cell7Weight37First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (118447/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (118447/300000 : ℝ)
  have h2 : (⟨(118447/300000:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (118447/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (599663632211/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6923446986999/1250000000000:ℚ), (55512963054767/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (55387575895992,55512963054767)) (right:=powerIntervalFromScaled (44/25:ℚ) (55387575895992,55512963054767)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6923446986999/1250000000000:ℚ), (28056313343489/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(56938428021079/10000000000000:ℚ), (28954115370481/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(74679832507/1250000000000:ℚ), (599663632211/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) (right:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(481296584541/2000000000000:ℚ), (96713750603/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13630146064001/2500000000000:ℚ), (55501747818257/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13630146064001/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight37Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((118447/300000 : ℝ)^p+(44/25 : ℝ)^p) (118447/300000 : ℝ) := by
  let v0 : ℝ := (118447/300000 : ℝ)
  have h0 : (⟨(118447/300000:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (118447/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(74679832507/1250000000000:ℚ), (599663632211/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) (right:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(6923446986999/1250000000000:ℚ), (55512963054767/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (55387575895992,55512963054767)) (right:=powerIntervalFromScaled (44/25:ℚ) (55387575895992,55512963054767)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3499063409753/625000000000:ℚ), (28056313343489/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57552594963617/10000000000000:ℚ), (28954115370481/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(481296584541/2000000000000:ℚ), (96713750603/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(27567375599271/5000000000000:ℚ), (55501747818257/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (27567375599271/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight37Data : MinorBoxPowers := ⟨⟨(597438660056,599663632211),(597438660056,599663632211)⟩,⟨(597438660056,599663632211),(597438660056,599663632211)⟩,⟨(55387575895992,55512963054767),(55387575895992,55512963054767)⟩,⟨(1468843079512,1479803938718),(1468843079512,1479803938718)⟩,⟨(180629901359280,180766345733404),(181322515560169,181459664328435)⟩⟩

theorem minor300Cell7Weight37 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(81924639/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight37First p hp y hy)
  have boundY : minorWeight p (118447/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (118447/300000 : ℝ) (118447/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (118447/300000 : ℝ) y,minorWeight_swap p (118447/300000 : ℝ) (118447/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(118447/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (118447/300000:ℚ)) (RatInterval.point_contains (118447/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor300Cell7Weight37Data.range (RatInterval.point (118447/300000:ℚ)) (RatInterval.point (118447/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((81924639/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight38First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (118447/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (118447/300000 : ℝ)
  have h2 : (⟨(118447/300000:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (118447/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(6923446986999/1250000000000:ℚ), (115332575816457/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (55387575895992,55512963054767)) (right:=powerIntervalFromScaled (56/25:ℚ) (114961123517431,115332575816457)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6923446986999/1250000000000:ℚ), (115332575816459/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(56938428021079/10000000000000:ℚ), (59511609121293/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(74679832507/1250000000000:ℚ), (599663632211/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) (right:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(481296584541/2000000000000:ℚ), (96713750603/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13630146064001/2500000000000:ℚ), (116616735319881/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13630146064001/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight38Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((118447/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (118447/300000 : ℝ)
  have h0 : (⟨(118447/300000:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (118447/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(74679832507/1250000000000:ℚ), (599663632211/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) (right:=powerIntervalFromScaled (118447/300000:ℚ) (597438660056,599663632211)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(74679832507/1250000000000:ℚ), (599663632213/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(614166942537/10000000000000:ℚ), (154713217111/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6923446986999/1250000000000:ℚ), (55512963054767/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (55387575895992,55512963054767)) (right:=powerIntervalFromScaled (44/25:ℚ) (55387575895992,55512963054767)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(44620231141811/2000000000000:ℚ), (223828267036821/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-55803525023571/2500000000000:ℚ), (-222482302840611/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-222482302840611/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight38Data : MinorBoxPowers := ⟨⟨(597438660056,599663632211),(597438660056,599663632211)⟩,⟨(55387575895992,55512963054767),(55387575895992,55512963054767)⟩,⟨(0,2),(0,2)⟩,⟨(6868418888628,6878426674632),(6868418888628,6878426674632)⟩,⟨(177456593040691,177589819045769),(178132512254413,178266422543314)⟩⟩

theorem minor300Cell7Weight38 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(77522357/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight38First p hp y hy)
  have boundY : minorWeight p (118447/300000 : ℝ) y (0 : ℝ)≤minorWeight p (118447/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (118447/300000 : ℝ) y,minorWeight_swap p (118447/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(118447/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (118447/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight38Data.range (RatInterval.point (118447/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((77522357/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight39Corner0 : MinorBoxPowers := ⟨⟨(4216642613635,4221449129796),(4216642613635,4221449129796)⟩,⟨(4216642613635,4221449129796),(4216642613635,4221449129796)⟩,⟨(35167062547851,35225530456101),(35167062547851,35225530456101)⟩,⟨(5555208327128,5567880217669),(5555208327128,5567880217669)⟩,⟨(116892787741203,116967803303783),(117197718685034,117273009656468)⟩⟩
private theorem minor300Cell7Weight39Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (199015703/5000000000 : ℝ)≤minorWeight p (225647/300000 : ℝ) (225647/300000 : ℝ) (454447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (225647/300000:ℚ))
    (RatInterval.point_contains (225647/300000:ℚ)) (RatInterval.point_contains (454447/300000:ℚ))
  have h0 : (((199015703/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight39Corner0.range
    (RatInterval.point (225647/300000:ℚ)) (RatInterval.point (225647/300000:ℚ))
    (RatInterval.point (454447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight39Corner1 : MinorBoxPowers := ⟨⟨(4216642613635,4221449129796),(4216642613635,4221449129796)⟩,⟨(35167062547851,35225530456101),(35167062547851,35225530456101)⟩,⟨(35167062547851,35225530456101),(35167062547851,35225530456101)⟩,⟨(11435550169166,11441520543543),(11435550169166,11441520543543)⟩,⟨(286270148398557,286520816083301),(287051153992589,287302709796017)⟩⟩
private theorem minor300Cell7Weight39Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (199015703/5000000000 : ℝ)≤minorWeight p (225647/300000 : ℝ) (454447/300000 : ℝ) (454447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (225647/300000:ℚ))
    (RatInterval.point_contains (454447/300000:ℚ)) (RatInterval.point_contains (454447/300000:ℚ))
  have h0 : (((199015703/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight39Corner1.range
    (RatInterval.point (225647/300000:ℚ)) (RatInterval.point (454447/300000:ℚ))
    (RatInterval.point (454447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight39Corner2 : MinorBoxPowers := ⟨⟨(35167062547851,35225530456101),(35167062547851,35225530456101)⟩,⟨(4216642613635,4221449129796),(4216642613635,4221449129796)⟩,⟨(35167062547851,35225530456101),(35167062547851,35225530456101)⟩,⟨(11435550169166,11441520543543),(11435550169166,11441520543543)⟩,⟨(286270148398557,286520816083301),(287051153992589,287302709796017)⟩⟩
private theorem minor300Cell7Weight39Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (199015703/5000000000 : ℝ)≤minorWeight p (454447/300000 : ℝ) (225647/300000 : ℝ) (454447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (454447/300000:ℚ))
    (RatInterval.point_contains (225647/300000:ℚ)) (RatInterval.point_contains (454447/300000:ℚ))
  have h0 : (((199015703/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight39Corner2.range
    (RatInterval.point (454447/300000:ℚ)) (RatInterval.point (225647/300000:ℚ))
    (RatInterval.point (454447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight39Corner3 : MinorBoxPowers := ⟨⟨(35167062547851,35225530456101),(35167062547851,35225530456101)⟩,⟨(35167062547851,35225530456101),(35167062547851,35225530456101)⟩,⟨(35167062547851,35225530456101),(35167062547851,35225530456101)⟩,⟨(23486821296297,23564983460473),(23486821296297,23564983460473)⟩,⟨(511190699787906,511715726449050),(512610598238154,513137454618039)⟩⟩
private theorem minor300Cell7Weight39Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (199015703/5000000000 : ℝ)≤minorWeight p (454447/300000 : ℝ) (454447/300000 : ℝ) (454447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (454447/300000:ℚ))
    (RatInterval.point_contains (454447/300000:ℚ)) (RatInterval.point_contains (454447/300000:ℚ))
  have h0 : (((199015703/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight39Corner3.range
    (RatInterval.point (454447/300000:ℚ)) (RatInterval.point (454447/300000:ℚ))
    (RatInterval.point (454447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight39 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (199015703/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight39Corner0Sound p hp) (minor300Cell7Weight39Corner1Sound p hp) (minor300Cell7Weight39Corner2Sound p hp) (minor300Cell7Weight39Corner3Sound p hp)

private def minor300Cell7Weight40Corner0 : MinorBoxPowers := ⟨⟨(3517620830776,3522472737264),(3517620830776,3522472737264)⟩,⟨(6442179742221,6445917954757),(6442179742221,6445917954757)⟩,⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(6033338314632,6045165989984),(6033338314632,6045165989984)⟩,⟨(45054509866958,45072209607053),(45103459437906,45121191192283)⟩⟩
private theorem minor300Cell7Weight40Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1093590509/10000000000 : ℝ)≤minorWeight p (70851/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (70851/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1093590509/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight40Corner0.range
    (RatInterval.point (70851/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight40Corner1 : MinorBoxPowers := ⟨⟨(3517620830776,3522472737264),(3517620830776,3522472737264)⟩,⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(7985696211239,7992661447089),(7985696211239,7992661447089)⟩,⟨(72911795967883,72949601800786),(72984865037930,73022727843558)⟩⟩
private theorem minor300Cell7Weight40Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1093590509/10000000000 : ℝ)≤minorWeight p (70851/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (70851/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1093590509/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight40Corner1.range
    (RatInterval.point (70851/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight40Corner2 : MinorBoxPowers := ⟨⟨(10760762818189,10761805132461),(10760762818189,10761805132461)⟩,⟨(6442179742221,6445917954757),(6442179742221,6445917954757)⟩,⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(8827817436516,8832084468647),(8827817436516,8832084468647)⟩,⟨(69288869794381,69323875171186),(69333209479818,69368248836537)⟩⟩
private theorem minor300Cell7Weight40Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1093590509/10000000000 : ℝ)≤minorWeight p (102451/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (102451/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1093590509/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight40Corner2.range
    (RatInterval.point (102451/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight40Corner3 : MinorBoxPowers := ⟨⟨(10760762818189,10761805132461),(10760762818189,10761805132461)⟩,⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(11677406566987,11684454704844),(11677406566987,11684454704844)⟩,⟨(101679277963941,101740828664031),(101746640042201,101808249112603)⟩⟩
private theorem minor300Cell7Weight40Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1093590509/10000000000 : ℝ)≤minorWeight p (102451/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (102451/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1093590509/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight40Corner3.range
    (RatInterval.point (102451/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight40 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1093590509/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight40Corner0Sound p hp) (minor300Cell7Weight40Corner1Sound p hp) (minor300Cell7Weight40Corner2Sound p hp) (minor300Cell7Weight40Corner3Sound p hp)

private def minor300Cell7Weight41Corner0 : MinorBoxPowers := ⟨⟨(6442179742221,6445917954757),(6442179742221,6445917954757)⟩,⟨(6442179742221,6445917954757),(6442179742221,6445917954757)⟩,⟨(10760762818189,10761805132461),(10760762818189,10761805132461)⟩,⟨(7413123678097,7421729421231),(7413123678097,7421729421231)⟩,⟨(42077953310740,42093732985188),(42103269128348,42119064906610)⟩⟩
private theorem minor300Cell7Weight41Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1274349411/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (102451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (102451/100000:ℚ))
  have h0 : (((1274349411/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (102451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight41Corner1 : MinorBoxPowers := ⟨⟨(6442179742221,6445917954757),(6442179742221,6445917954757)⟩,⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(10760762818189,10761805132461),(10760762818189,10761805132461)⟩,⟨(9811973170153,9812695087956),(9811973170153,9812695087956)⟩,⟨(69288869794381,69323875171186),(69333209479818,69368248836537)⟩⟩
private theorem minor300Cell7Weight41Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1274349411/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (102451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (102451/100000:ℚ))
  have h0 : (((1274349411/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (102451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight41Corner2 : MinorBoxPowers := ⟨⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(6442179742221,6445917954757),(6442179742221,6445917954757)⟩,⟨(10760762818189,10761805132461),(10760762818189,10761805132461)⟩,⟨(9811973170153,9812695087956),(9811973170153,9812695087956)⟩,⟨(69288869794381,69323875171186),(69333209479818,69368248836537)⟩⟩
private theorem minor300Cell7Weight41Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1274349411/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (102451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (102451/100000:ℚ))
  have h0 : (((1274349411/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (102451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight41Corner3 : MinorBoxPowers := ⟨⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(14673288911204,14680723263803),(14673288911204,14680723263803)⟩,⟨(10760762818189,10761805132461),(10760762818189,10761805132461)⟩,⟨(12973928234804,12987078277985),(12973928234804,12987078277985)⟩,⟨(101679277963941,101740828664031),(101746640042201,101808249112603)⟩⟩
private theorem minor300Cell7Weight41Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1274349411/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (102451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (102451/100000:ℚ))
  have h0 : (((1274349411/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (102451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight41 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1274349411/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight41Corner0Sound p hp) (minor300Cell7Weight41Corner1Sound p hp) (minor300Cell7Weight41Corner2Sound p hp) (minor300Cell7Weight41Corner3Sound p hp)

private theorem minor300Cell7Weight42First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (42649/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (42649/100000 : ℝ)
  have h2 : (⟨(42649/100000:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (42649/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (757467503637/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52577944091717/10000000000000:ℚ), (26346673471063/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (52577944091717,52693346942126)) (right:=powerIntervalFromScaled (173/100:ℚ) (52577944091717,52693346942126)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52577944091717/10000000000000:ℚ), (53450814445763/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10810025305257/2000000000000:ℚ), (13790310127007/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(754889945847/10000000000000:ℚ), (757467503637/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) (right:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3040696701871/10000000000000:ℚ), (610821794933/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2549800877581/500000000000:ℚ), (52120543806157/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2549800877581/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight42Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((42649/100000 : ℝ)^p+(173/100 : ℝ)^p) (42649/100000 : ℝ) := by
  let v0 : ℝ := (42649/100000 : ℝ)
  have h0 : (⟨(42649/100000:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (42649/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(754889945847/10000000000000:ℚ), (757467503637/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) (right:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(52577944091717/10000000000000:ℚ), (26346673471063/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (52577944091717,52693346942126)) (right:=powerIntervalFromScaled (173/100:ℚ) (52577944091717,52693346942126)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13333208509391/2500000000000:ℚ), (53450814445763/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10965230678123/2000000000000:ℚ), (13790310127007/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3040696701871/10000000000000:ℚ), (610821794933/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1035440888319/200000000000:ℚ), (52120543806157/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1035440888319/200000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight42Data : MinorBoxPowers := ⟨⟨(754889945847,757467503637),(754889945847,757467503637)⟩,⟨(754889945847,757467503637),(754889945847,757467503637)⟩,⟨(52577944091717,52693346942126),(52577944091717,52693346942126)⟩,⟨(1722391493056,1734173721802),(1722391493056,1734173721802)⟩,⟨(167529325187405,167652579923293),(168153294457778,168277171495670)⟩⟩

theorem minor300Cell7Weight42 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(103514637/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight42First p hp y hy)
  have boundY : minorWeight p (42649/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (42649/100000 : ℝ) (42649/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (42649/100000 : ℝ) y,minorWeight_swap p (42649/100000 : ℝ) (42649/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(42649/100000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (42649/100000:ℚ)) (RatInterval.point_contains (42649/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor300Cell7Weight42Data.range (RatInterval.point (42649/100000:ℚ)) (RatInterval.point (42649/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((103514637/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight43First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (42649/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (42649/100000 : ℝ)
  have h2 : (⟨(42649/100000:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (42649/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(52577944091717/10000000000000:ℚ), (60039961259597/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (52577944091717,52693346942126)) (right:=powerIntervalFromScaled (227/100:ℚ) (119686811006624,120079922519194)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52577944091717/10000000000000:ℚ), (30019980629799/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10810025305257/2000000000000:ℚ), (123922480039811/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(754889945847/10000000000000:ℚ), (757467503637/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) (right:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3040696701871/10000000000000:ℚ), (610821794933/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(2549800877581/500000000000:ℚ), (6044089166897/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (2549800877581/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight43Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((42649/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (42649/100000 : ℝ)
  have h0 : (⟨(42649/100000:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (42649/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(754889945847/10000000000000:ℚ), (757467503637/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) (right:=powerIntervalFromScaled (42649/100000:ℚ) (754889945847,757467503637)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(754889945847/10000000000000:ℚ), (757467503639/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(77602686433/1000000000000:ℚ), (195426615939/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(52577944091717/10000000000000:ℚ), (26346673471063/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (52577944091717,52693346942126)) (right:=powerIntervalFromScaled (173/100:ℚ) (52577944091717,52693346942126)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(52945989700359/2500000000000:ℚ), (212459574870653/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-211683548006323/10000000000000:ℚ), (-2637528154221/125000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-2637528154221/125000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight43Data : MinorBoxPowers := ⟨⟨(754889945847,757467503637),(754889945847,757467503637)⟩,⟨(52577944091717,52693346942126),(52577944091717,52693346942126)⟩,⟨(0,2),(0,2)⟩,⟨(7306838599616,7315730435079),(7306838599616,7315730435079)⟩,⟨(163643446207923,163762839198884),(164248350364703,164368342933398)⟩⟩

theorem minor300Cell7Weight43 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(223526533/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight43First p hp y hy)
  have boundY : minorWeight p (42649/100000 : ℝ) y (0 : ℝ)≤minorWeight p (42649/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (42649/100000 : ℝ) y,minorWeight_swap p (42649/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(42649/100000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (42649/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight43Data.range (RatInterval.point (42649/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((223526533/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight44Corner0 : MinorBoxPowers := ⟨⟨(3472356398136,3477205282808),(3472356398136,3477205282808)⟩,⟨(3472356398136,3477205282808),(3472356398136,3477205282808)⟩,⟨(38551095131298,38619876132543),(38551095131298,38619876132543)⟩,⟨(4867266651825,4880869686954),(4867266651825,4880869686954)⟩,⟨(125500964308586,125583832530882),(125862648740394,125945850355291)⟩⟩
private theorem minor300Cell7Weight44Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (168802243/5000000000 : ℝ)≤minorWeight p (70549/100000 : ℝ) (70549/100000 : ℝ) (156149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (70549/100000:ℚ))
    (RatInterval.point_contains (70549/100000:ℚ)) (RatInterval.point_contains (156149/100000:ℚ))
  have h0 : (((168802243/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight44Corner0.range
    (RatInterval.point (70549/100000:ℚ)) (RatInterval.point (70549/100000:ℚ))
    (RatInterval.point (156149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight44Corner1 : MinorBoxPowers := ⟨⟨(3472356398136,3477205282808),(3472356398136,3477205282808)⟩,⟨(38551095131298,38619876132543),(38551095131298,38619876132543)⟩,⟨(38551095131298,38619876132543),(38551095131298,38619876132543)⟩,⟨(11046047627409,11050324504432),(11046047627409,11050324504432)⟩,⟨(325928994472047,326225432606048),(326891440607437,327189005833239)⟩⟩
private theorem minor300Cell7Weight44Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (168802243/5000000000 : ℝ)≤minorWeight p (70549/100000 : ℝ) (156149/100000 : ℝ) (156149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (70549/100000:ℚ))
    (RatInterval.point_contains (156149/100000:ℚ)) (RatInterval.point_contains (156149/100000:ℚ))
  have h0 : (((168802243/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight44Corner1.range
    (RatInterval.point (70549/100000:ℚ)) (RatInterval.point (156149/100000:ℚ))
    (RatInterval.point (156149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight44Corner2 : MinorBoxPowers := ⟨⟨(38551095131298,38619876132543),(38551095131298,38619876132543)⟩,⟨(3472356398136,3477205282808),(3472356398136,3477205282808)⟩,⟨(38551095131298,38619876132543),(38551095131298,38619876132543)⟩,⟨(11046047627409,11050324504432),(11046047627409,11050324504432)⟩,⟨(325928994472047,326225432606048),(326891440607437,327189005833239)⟩⟩
private theorem minor300Cell7Weight44Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (168802243/5000000000 : ℝ)≤minorWeight p (156149/100000 : ℝ) (70549/100000 : ℝ) (156149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (156149/100000:ℚ))
    (RatInterval.point_contains (70549/100000:ℚ)) (RatInterval.point_contains (156149/100000:ℚ))
  have h0 : (((168802243/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight44Corner2.range
    (RatInterval.point (156149/100000:ℚ)) (RatInterval.point (70549/100000:ℚ))
    (RatInterval.point (156149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight44Corner3 : MinorBoxPowers := ⟨⟨(38551095131298,38619876132543),(38551095131298,38619876132543)⟩,⟨(38551095131298,38619876132543),(38551095131298,38619876132543)⟩,⟨(38551095131298,38619876132543),(38551095131298,38619876132543)⟩,⟨(24998653111592,25087935465258),(24998653111592,25087935465258)⟩,⟨(595946089607996,596582045522244),(597722524484166,598360840807755)⟩⟩
private theorem minor300Cell7Weight44Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (168802243/5000000000 : ℝ)≤minorWeight p (156149/100000 : ℝ) (156149/100000 : ℝ) (156149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (156149/100000:ℚ))
    (RatInterval.point_contains (156149/100000:ℚ)) (RatInterval.point_contains (156149/100000:ℚ))
  have h0 : (((168802243/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight44Corner3.range
    (RatInterval.point (156149/100000:ℚ)) (RatInterval.point (156149/100000:ℚ))
    (RatInterval.point (156149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight44 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (168802243/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight44Corner0Sound p hp) (minor300Cell7Weight44Corner1Sound p hp) (minor300Cell7Weight44Corner2Sound p hp) (minor300Cell7Weight44Corner3Sound p hp)

private def minor300Cell7Weight45Corner0 : MinorBoxPowers := ⟨⟨(3272679902722,3277506023111),(3272679902722,3277506023111)⟩,⟨(6109394685237,6113367545567),(6109394685237,6113367545567)⟩,⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(5781603971862,5793895171987),(5781603971862,5793895171987)⟩,⟨(45107566390761,45125300831821),(45160551628858,45178320740523)⟩⟩
private theorem minor300Cell7Weight45Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1031495059/10000000000 : ℝ)≤minorWeight p (207553/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (207553/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((1031495059/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight45Corner0.range
    (RatInterval.point (207553/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight45Corner1 : MinorBoxPowers := ⟨⟨(3272679902722,3277506023111),(3272679902722,3277506023111)⟩,⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(7898200966204,7905427453053),(7898200966204,7905427453053)⟩,⟨(76447060012346,76487643893339),(76529770372684,76570419767328)⟩⟩
private theorem minor300Cell7Weight45Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1031495059/10000000000 : ℝ)≤minorWeight p (207553/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (207553/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((1031495059/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight45Corner1.range
    (RatInterval.point (207553/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight45Corner2 : MinorBoxPowers := ⟨⟨(11299623268413,11301447241875),(11299623268413,11301447241875)⟩,⟨(6109394685237,6113367545567),(6109394685237,6113367545567)⟩,⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(8815471379151,8819780286367),(8815471379151,8819780286367)⟩,⟨(72221129629249,72258397889588),(72274038527425,72311347908030)⟩⟩
private theorem minor300Cell7Weight45Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1031495059/10000000000 : ℝ)≤minorWeight p (312353/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (312353/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((1031495059/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight45Corner2.range
    (RatInterval.point (312353/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight45Corner3 : MinorBoxPowers := ⟨⟨(11299623268413,11301447241875),(11299623268413,11301447241875)⟩,⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(12034068814852,12042741928231),(12034068814852,12042741928231)⟩,⟨(109103710351278,109171762924405),(109186023635407,109254149050287)⟩⟩
private theorem minor300Cell7Weight45Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1031495059/10000000000 : ℝ)≤minorWeight p (312353/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (312353/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((1031495059/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight45Corner3.range
    (RatInterval.point (312353/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight45 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1031495059/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight45Corner0Sound p hp) (minor300Cell7Weight45Corner1Sound p hp) (minor300Cell7Weight45Corner2Sound p hp) (minor300Cell7Weight45Corner3Sound p hp)

private def minor300Cell7Weight46Corner0 : MinorBoxPowers := ⟨⟨(6109394685237,6113367545567),(6109394685237,6113367545567)⟩,⟨(6109394685237,6113367545567),(6109394685237,6113367545567)⟩,⟨(11299623268413,11301447241875),(11299623268413,11301447241875)⟩,⟨(7150240714554,7159543156271),(7150240714554,7159543156271)⟩,⟨(41702121565792,41717662636440),(41731051184681,41746610590522)⟩⟩
private theorem minor300Cell7Weight46Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (243998309/2000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (312353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (312353/300000:ℚ))
  have h0 : (((243998309/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (312353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight46Corner1 : MinorBoxPowers := ⟨⟨(6109394685237,6113367545567),(6109394685237,6113367545567)⟩,⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(11299623268413,11301447241875),(11299623268413,11301447241875)⟩,⟨(9767884205686,9768773396619),(9767884205686,9768773396619)⟩,⟨(72221129629249,72258397889588),(72274038527425,72311347908030)⟩⟩
private theorem minor300Cell7Weight46Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (243998309/2000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (312353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (312353/300000:ℚ))
  have h0 : (((243998309/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (312353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight46Corner2 : MinorBoxPowers := ⟨⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(6109394685237,6113367545567),(6109394685237,6113367545567)⟩,⟨(11299623268413,11301447241875),(11299623268413,11301447241875)⟩,⟨(9767884205686,9768773396619),(9767884205686,9768773396619)⟩,⟨(72221129629249,72258397889588),(72274038527425,72311347908030)⟩⟩
private theorem minor300Cell7Weight46Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (243998309/2000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (312353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (312353/300000:ℚ))
  have h0 : (((243998309/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (312353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight46Corner3 : MinorBoxPowers := ⟨⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(15268383531220,15276921673372),(15268383531220,15276921673372)⟩,⟨(11299623268413,11301447241875),(11299623268413,11301447241875)⟩,⟨(13328913813570,13343825147242),(13328913813570,13343825147242)⟩,⟨(109103710351278,109171762924405),(109186023635407,109254149050287)⟩⟩
private theorem minor300Cell7Weight46Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (243998309/2000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (312353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (312353/300000:ℚ))
  have h0 : (((243998309/2000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (312353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight46 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (243998309/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight46Corner0Sound p hp) (minor300Cell7Weight46Corner1Sound p hp) (minor300Cell7Weight46Corner2Sound p hp) (minor300Cell7Weight46Corner3Sound p hp)

private theorem minor300Cell7Weight47First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (137447/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (137447/300000 : ℝ)
  have h2 : (⟨(137447/300000:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (137447/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (470457534007/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(24932701539099/5000000000000:ℚ), (1249283886189/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (49865403078198,49971355447560)) (right:=powerIntervalFromScaled (17/10:ℚ) (49865403078198,49971355447560)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24932701539099/5000000000000:ℚ), (25456135257787/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51261634364387/10000000000000:ℚ), (52541463172073/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(468990973243/5000000000000:ℚ), (470457534007/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) (right:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(755638256089/2000000000000:ℚ), (3793769554233/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23733932405077/5000000000000:ℚ), (12190817972907/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23733932405077/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight47Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((137447/300000 : ℝ)^p+(17/10 : ℝ)^p) (137447/300000 : ℝ) := by
  let v0 : ℝ := (137447/300000 : ℝ)
  have h0 : (⟨(137447/300000:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (137447/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(468990973243/5000000000000:ℚ), (470457534007/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) (right:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(24932701539099/5000000000000:ℚ), (1249283886189/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (49865403078198,49971355447560)) (right:=powerIntervalFromScaled (17/10:ℚ) (49865403078198,49971355447560)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12700846256171/2500000000000:ℚ), (25456135257787/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(417807038443/80000000000:ℚ), (52541463172073/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(755638256089/2000000000000:ℚ), (3793769554233/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(24216055125571/5000000000000:ℚ), (12190817972907/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (24216055125571/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight47Data : MinorBoxPowers := ⟨⟨(937981946486,940915068014),(937981946486,940915068014)⟩,⟨(937981946486,940915068014),(937981946486,940915068014)⟩,⟨(49865403078198,49971355447560),(49865403078198,49971355447560)⟩,⟨(1996792411110,2009300097741),(1996792411110,2009300097741)⟩,⟨(155571530195671,155682979112349),(156133317122512,156245315450808)⟩⟩

theorem minor300Cell7Weight47 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(129156029/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight47First p hp y hy)
  have boundY : minorWeight p (137447/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (137447/300000 : ℝ) (137447/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (137447/300000 : ℝ) y,minorWeight_swap p (137447/300000 : ℝ) (137447/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(137447/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (137447/300000:ℚ)) (RatInterval.point_contains (137447/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor300Cell7Weight47Data.range (RatInterval.point (137447/300000:ℚ)) (RatInterval.point (137447/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((129156029/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell7CertifiedGain6 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((7/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 6 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 6 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(222553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737260929/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737260929/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(222553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737260929/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737260929/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1679411679/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1393028111/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1679411679/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1393028111/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(222553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737260929/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737260929/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1679411679/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1393028111/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1679411679/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1393028111/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(222553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737260929/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737260929/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(179/100 : ℝ) := by norm_num
    have hPow : 0<(179/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(179/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(179/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((17711703/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(63926923/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((46247291/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(333841079/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((46247291/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(333841079/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(179/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight31 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1679411679/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1393028111/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1679411679/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1393028111/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(222553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737260929/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737260929/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(222553/300000:ℚ), (297353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(222553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight30 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((737260929/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((737260929/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(611538679/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((46247291/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(333841079/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(179/100 : ℝ) := by norm_num
    have hPow : 0<(179/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(179/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(179/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((17711703/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(63926923/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((46247291/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(333841079/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((46247291/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(333841079/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(179/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight33 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((46247291/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(333841079/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (108947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(179/100 : ℝ) := by norm_num
    have hPow : 0<(179/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(179/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(179/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight32 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((17711703/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(63926923/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(239647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((58286833/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((58286833/1250000000:ℚ):ℚ):ℝ)≤(58286833/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(239647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((58286833/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((58286833/1250000000:ℚ):ℚ):ℝ)≤(58286833/1250000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(239647/300000:ℚ), (440447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(239647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight34 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((58286833/1250000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((58286833/1250000000:ℚ):ℚ):ℝ)≤(58286833/1250000000 : ℝ)).trans bound)

theorem moving300BernsteinCell7CertifiedGain7 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((2/3:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 7 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 7 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(217553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((348872567/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((348872567/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(217553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((348872567/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((348872567/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((802891017/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(332988561/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((802891017/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(332988561/2500000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(217553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((348872567/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((348872567/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((802891017/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(332988561/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((802891017/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(332988561/2500000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(217553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((348872567/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((348872567/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(44/25 : ℝ) := by norm_num
    have hPow : 0<(44/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(44/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(44/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22698181/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(81924639/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((53696193/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(77522357/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((53696193/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(77522357/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(22/25 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight36 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((802891017/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(332988561/2500000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((802891017/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(332988561/2500000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(217553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((348872567/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((348872567/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(217553/300000:ℚ), (302353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(217553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight35 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((348872567/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((348872567/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1157522719/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((53696193/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(77522357/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(44/25 : ℝ) := by norm_num
    have hPow : 0<(44/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(44/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(44/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22698181/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(81924639/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((53696193/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(77522357/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((53696193/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(77522357/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(44/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight38 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((53696193/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(77522357/2000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (118447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(44/25 : ℝ) := by norm_num
    have hPow : 0<(44/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(44/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(44/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight37 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((22698181/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(81924639/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(225647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((199015703/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((199015703/5000000000:ℚ):ℚ):ℝ)≤(199015703/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(225647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((199015703/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((199015703/5000000000:ℚ):ℚ):ℝ)≤(199015703/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(225647/300000:ℚ), (454447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(225647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight39 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((199015703/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((199015703/5000000000:ℚ):ℚ):ℝ)≤(199015703/5000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell7CertifiedGain8 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((3/4:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 8 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 8 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((329603663/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((329603663/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((329603663/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((329603663/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((768167299/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1274349411/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((768167299/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1274349411/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((329603663/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((329603663/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((768167299/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1274349411/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((768167299/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1274349411/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((329603663/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((329603663/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(173/100 : ℝ) := by norm_num
    have hPow : 0<(173/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(173/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(173/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28679943/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(103514637/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((247722579/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(223526533/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((247722579/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(223526533/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(173/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight41 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((768167299/5000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1274349411/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((768167299/5000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1274349411/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((329603663/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((329603663/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(70851/100000:ℚ), (102451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight40 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((329603663/2500000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((329603663/2500000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1093590509/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((247722579/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(223526533/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(173/100 : ℝ) := by norm_num
    have hPow : 0<(173/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(173/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(173/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28679943/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(103514637/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((247722579/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(223526533/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((247722579/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(223526533/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(173/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight43 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((247722579/5000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(223526533/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (42649/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(173/100 : ℝ) := by norm_num
    have hPow : 0<(173/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(173/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(173/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight42 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((28679943/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(103514637/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((168802243/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((168802243/5000000000:ℚ):ℚ):ℝ)≤(168802243/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((168802243/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((168802243/5000000000:ℚ):ℚ):ℝ)≤(168802243/5000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(70549/100000:ℚ), (156149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(70549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight44 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((168802243/5000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((168802243/5000000000:ℚ):ℚ):ℝ)≤(168802243/5000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false
private theorem minor300Cell7Weight48First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (137447/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (137447/300000 : ℝ)
  have h2 : (⟨(137447/300000:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (137447/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(24932701539099/5000000000000:ℚ), (62478242314991/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (49865403078198,49971355447560)) (right:=powerIntervalFromScaled (23/10:ℚ) (124540867772489,124956484629982)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24932701539099/5000000000000:ℚ), (3904890144687/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51261634364387/10000000000000:ℚ), (4029846629317/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(468990973243/5000000000000:ℚ), (470457534007/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) (right:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(755638256089/2000000000000:ℚ), (3793769554233/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23733932405077/5000000000000:ℚ), (125176900857699/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23733932405077/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight48Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((137447/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (137447/300000 : ℝ)
  have h0 : (⟨(137447/300000:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (137447/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(468990973243/5000000000000:ℚ), (470457534007/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) (right:=powerIntervalFromScaled (137447/300000:ℚ) (937981946486,940915068014)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(468990973243/5000000000000:ℚ), (58807191751/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(964245440987/10000000000000:ℚ), (971024350193/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24932701539099/5000000000000:ℚ), (1249283886189/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (49865403078198,49971355447560)) (right:=powerIntervalFromScaled (17/10:ℚ) (49865403078198,49971355447560)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(200857843598981/10000000000000:ℚ), (100742252582281/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-8020810388943/400000000000:ℚ), (-49971704812197/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-49971704812197/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight48Data : MinorBoxPowers := ⟨⟨(937981946486,940915068014),(937981946486,940915068014)⟩,⟨(49865403078198,49971355447560),(49865403078198,49971355447560)⟩,⟨(0,2),(0,2)⟩,⟨(7726623410435,7734351294611),(7726623410435,7734351294611)⟩,⟨(150891075268671,150997967614727),(151431460698401,151538877212459)⟩⟩

theorem minor300Cell7Weight48 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(512578447/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight48First p hp y hy)
  have boundY : minorWeight p (137447/300000 : ℝ) y (0 : ℝ)≤minorWeight p (137447/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (137447/300000 : ℝ) y,minorWeight_swap p (137447/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(137447/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (137447/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight48Data.range (RatInterval.point (137447/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((512578447/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight49Corner0 : MinorBoxPowers := ⟨⟨(2821678462177,2826392339433),(2821678462177,2826392339433)⟩,⟨(2821678462177,2826392339433),(2821678462177,2826392339433)⟩,⟨(42146572324798,42226741899385),(42146572324798,42226741899385)⟩,⟨(4226094054038,4240226017753),(4226094054038,4240226017753)⟩,⟨(136245215473497,136338100294257),(136671995072482,136765282458964)⟩⟩
private theorem minor300Cell7Weight49Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (284642461/10000000000 : ℝ)≤minorWeight p (197647/300000 : ℝ) (197647/300000 : ℝ) (482447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197647/300000:ℚ))
    (RatInterval.point_contains (197647/300000:ℚ)) (RatInterval.point_contains (482447/300000:ℚ))
  have h0 : (((284642461/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight49Corner0.range
    (RatInterval.point (197647/300000:ℚ)) (RatInterval.point (197647/300000:ℚ))
    (RatInterval.point (482447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight49Corner1 : MinorBoxPowers := ⟨⟨(2821678462177,2826392339433),(2821678462177,2826392339433)⟩,⟨(42146572324798,42226741899385),(42146572324798,42226741899385)⟩,⟨(42146572324798,42226741899385),(42146572324798,42226741899385)⟩,⟨(10612068695672,10614522011194),(10612068695672,10614522011194)⟩,⟨(371293874407870,371644209458359),(372469247692329,372820999233376)⟩⟩
private theorem minor300Cell7Weight49Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (284642461/10000000000 : ℝ)≤minorWeight p (197647/300000 : ℝ) (482447/300000 : ℝ) (482447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197647/300000:ℚ))
    (RatInterval.point_contains (482447/300000:ℚ)) (RatInterval.point_contains (482447/300000:ℚ))
  have h0 : (((284642461/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight49Corner1.range
    (RatInterval.point (197647/300000:ℚ)) (RatInterval.point (482447/300000:ℚ))
    (RatInterval.point (482447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight49Corner2 : MinorBoxPowers := ⟨⟨(42146572324798,42226741899385),(42146572324798,42226741899385)⟩,⟨(2821678462177,2826392339433),(2821678462177,2826392339433)⟩,⟨(42146572324798,42226741899385),(42146572324798,42226741899385)⟩,⟨(10612068695672,10614522011194),(10612068695672,10614522011194)⟩,⟨(371293874407870,371644209458359),(372469247692329,372820999233376)⟩⟩
private theorem minor300Cell7Weight49Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (284642461/10000000000 : ℝ)≤minorWeight p (482447/300000 : ℝ) (197647/300000 : ℝ) (482447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (482447/300000:ℚ))
    (RatInterval.point_contains (197647/300000:ℚ)) (RatInterval.point_contains (482447/300000:ℚ))
  have h0 : (((284642461/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight49Corner2.range
    (RatInterval.point (482447/300000:ℚ)) (RatInterval.point (197647/300000:ℚ))
    (RatInterval.point (482447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight49Corner3 : MinorBoxPowers := ⟨⟨(42146572324798,42226741899385),(42146572324798,42226741899385)⟩,⟨(42146572324798,42226741899385),(42146572324798,42226741899385)⟩,⟨(42146572324798,42226741899385),(42146572324798,42226741899385)⟩,⟨(26558962076602,26660097027040),(26558962076602,26660097027040)⟩,⟨(691622172175966,692387126080946),(693820254298147,694588214436064)⟩⟩
private theorem minor300Cell7Weight49Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (284642461/10000000000 : ℝ)≤minorWeight p (482447/300000 : ℝ) (482447/300000 : ℝ) (482447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (482447/300000:ℚ))
    (RatInterval.point_contains (482447/300000:ℚ)) (RatInterval.point_contains (482447/300000:ℚ))
  have h0 : (((284642461/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight49Corner3.range
    (RatInterval.point (482447/300000:ℚ)) (RatInterval.point (482447/300000:ℚ))
    (RatInterval.point (482447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight49 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (284642461/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight49Corner0Sound p hp) (minor300Cell7Weight49Corner1Sound p hp) (minor300Cell7Weight49Corner2Sound p hp) (minor300Cell7Weight49Corner3Sound p hp)

private def minor300Cell7Weight50Corner0 : MinorBoxPowers := ⟨⟨(3039440409065,3044219498839),(3039440409065,3044219498839)⟩,⟨(5788331477246,5792508073363),(5788331477246,5792508073363)⟩,⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(5535275297840,5547979016974),(5535275297840,5547979016974)⟩,⟨(45281077114972,45298925152262),(45338191554979,45356077022693)⟩⟩
private theorem minor300Cell7Weight50Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (485703513/5000000000 : ℝ)≤minorWeight p (202553/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (202553/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((485703513/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight50Corner0.range
    (RatInterval.point (202553/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight50Corner1 : MinorBoxPowers := ⟨⟨(3039440409065,3044219498839),(3039440409065,3044219498839)⟩,⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(7805615200783,7813114058471),(7805615200783,7813114058471)⟩,⟨(80216919131209,80260512413284),(80310035146545,80353703355877)⟩⟩
private theorem minor300Cell7Weight50Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (485703513/5000000000 : ℝ)≤minorWeight p (202553/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (202553/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((485703513/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight50Corner1.range
    (RatInterval.point (202553/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight50Corner2 : MinorBoxPowers := ⟨⟨(11856263920953,11858931038220),(11856263920953,11858931038220)⟩,⟨(5788331477246,5792508073363),(5788331477246,5792508073363)⟩,⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(8797986260695,8802354359249),(8797986260695,8802354359249)⟩,⟨(75372500561856,75412235433406),(75434630871395,75474414723681)⟩⟩
private theorem minor300Cell7Weight50Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (485703513/5000000000 : ℝ)≤minorWeight p (317353/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (317353/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((485703513/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight50Corner2.range
    (RatInterval.point (317353/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight50Corner3 : MinorBoxPowers := ⟨⟨(11856263920953,11858931038220),(11856263920953,11858931038220)⟩,⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(12396189383824,12406554615194),(12396189383824,12406554615194)⟩,⟨(116958939899655,117034015192202),(117057795852148,117132960421712)⟩⟩
private theorem minor300Cell7Weight50Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (485703513/5000000000 : ℝ)≤minorWeight p (317353/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (317353/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((485703513/5000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight50Corner3.range
    (RatInterval.point (317353/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight50 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (485703513/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight50Corner0Sound p hp) (minor300Cell7Weight50Corner1Sound p hp) (minor300Cell7Weight50Corner2Sound p hp) (minor300Cell7Weight50Corner3Sound p hp)

private def minor300Cell7Weight51Corner0 : MinorBoxPowers := ⟨⟨(5788331477246,5792508073363),(5788331477246,5792508073363)⟩,⟨(5788331477246,5792508073363),(5788331477246,5792508073363)⟩,⟨(11856263920953,11858931038220),(11856263920953,11858931038220)⟩,⟨(6892247831135,6902197683182),(6892247831135,6902197683182)⟩,⟨(41449328027572,41464709104510),(41481882025431,41497283683352)⟩⟩
private theorem minor300Cell7Weight51Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1168656779/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (317353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (317353/300000:ℚ))
  have h0 : (((1168656779/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (317353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight51Corner1 : MinorBoxPowers := ⟨⟨(5788331477246,5792508073363),(5788331477246,5792508073363)⟩,⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(11856263920953,11858931038220),(11856263920953,11858931038220)⟩,⟨(9719161476805,9720234627390),(9719161476805,9720234627390)⟩,⟨(75372500561856,75412235433406),(75434630871395,75474414723681)⟩⟩
private theorem minor300Cell7Weight51Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1168656779/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (317353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (317353/300000:ℚ))
  have h0 : (((1168656779/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (317353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight51Corner2 : MinorBoxPowers := ⟨⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(5788331477246,5792508073363),(5788331477246,5792508073363)⟩,⟨(11856263920953,11858931038220),(11856263920953,11858931038220)⟩,⟨(9719161476805,9720234627390),(9719161476805,9720234627390)⟩,⟨(75372500561856,75412235433406),(75434630871395,75474414723681)⟩⟩
private theorem minor300Cell7Weight51Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1168656779/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (317353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (317353/300000:ℚ))
  have h0 : (((1168656779/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (317353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight51Corner3 : MinorBoxPowers := ⟨⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(15879429738231,15889133196861),(15879429738231,15889133196861)⟩,⟨(11856263920953,11858931038220),(11856263920953,11858931038220)⟩,⟨(13688822828374,13705557624539),(13688822828374,13705557624539)⟩,⟨(116958939899655,117034015192202),(117057795852148,117132960421712)⟩⟩
private theorem minor300Cell7Weight51Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1168656779/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (317353/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (317353/300000:ℚ))
  have h0 : (((1168656779/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (317353/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight51 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1168656779/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight51Corner0Sound p hp) (minor300Cell7Weight51Corner1Sound p hp) (minor300Cell7Weight51Corner2Sound p hp) (minor300Cell7Weight51Corner3Sound p hp)

private theorem minor300Cell7Weight52First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (146947/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (146947/300000 : ℝ)
  have h2 : (⟨(146947/300000:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146947/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1151965608109/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(23624111241389/5000000000000:ℚ), (47345241975721/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47248222482778,47345241975721)) (right:=powerIntervalFromScaled (167/100:ℚ) (47248222482778,47345241975721)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23624111241389/5000000000000:ℚ), (4849720758383/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9714234542459/2000000000000:ℚ), (50049118226513/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(229736323637/2000000000000:ℚ), (1151965608109/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) (right:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4626889558049/10000000000000:ℚ), (580590666487/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43926447380399/10000000000000:ℚ), (2838889291779/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43926447380399/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight52Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((146947/300000 : ℝ)^p+(167/100 : ℝ)^p) (146947/300000 : ℝ) := by
  let v0 : ℝ := (146947/300000 : ℝ)
  have h0 : (⟨(146947/300000:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146947/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(229736323637/2000000000000:ℚ), (1151965608109/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) (right:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(23624111241389/5000000000000:ℚ), (47345241975721/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47248222482778,47345241975721)) (right:=powerIntervalFromScaled (167/100:ℚ) (47248222482778,47345241975721)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48396904100963/10000000000000:ℚ), (4849720758383/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(49752017415789/10000000000000:ℚ), (50049118226513/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4626889558049/10000000000000:ℚ), (580590666487/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(45107292083893/10000000000000:ℚ), (2838889291779/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (45107292083893/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight52Data : MinorBoxPowers := ⟨⟨(1148681618185,1151965608109),(1148681618185,1151965608109)⟩,⟨(1148681618185,1151965608109),(1148681618185,1151965608109)⟩,⟨(47248222482778,47345241975721),(47248222482778,47345241975721)⟩,⟨(2292141714414,2305266552921),(2292141714414,2305266552921)⟩,⟨(144705105747359,144806034239911),(145210629085933,145312042397897)⟩⟩

theorem minor300Cell7Weight52 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(79653947/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight52First p hp y hy)
  have boundY : minorWeight p (146947/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (146947/300000 : ℝ) (146947/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (146947/300000 : ℝ) y,minorWeight_swap p (146947/300000 : ℝ) (146947/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(146947/300000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (146947/300000:ℚ)) (RatInterval.point_contains (146947/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor300Cell7Weight52Data.range (RatInterval.point (146947/300000:ℚ)) (RatInterval.point (146947/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((79653947/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight53First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (146947/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (146947/300000 : ℝ)
  have h2 : (⟨(146947/300000:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146947/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(23624111241389/5000000000000:ℚ), (25992804971409/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47248222482778,47345241975721)) (right:=powerIntervalFromScaled (233/100:ℚ) (129525038147473,129964024857045)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23624111241389/5000000000000:ℚ), (129964024857047/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9714234542459/2000000000000:ℚ), (134122873652473/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(229736323637/2000000000000:ℚ), (1151965608109/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) (right:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4626889558049/10000000000000:ℚ), (580590666487/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43926447380399/10000000000000:ℚ), (16186998011803/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43926447380399/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight53Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((146947/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (146947/300000 : ℝ)
  have h0 : (⟨(146947/300000:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (146947/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(229736323637/2000000000000:ℚ), (1151965608109/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) (right:=powerIntervalFromScaled (146947/300000:ℚ) (1148681618185,1151965608109)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(229736323637/2000000000000:ℚ), (1151965608111/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(590422351747/5000000000000:ℚ), (1188828507571/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(23624111241389/5000000000000:ℚ), (47345241975721/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (47248222482778,47345241975721)) (right:=powerIntervalFromScaled (167/100:ℚ) (47248222482778,47345241975721)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(190315840160629/10000000000000:ℚ), (47724003911527/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-94857585471307/5000000000000:ℚ), (-94563505826529/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-94563505826529/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight53Data : MinorBoxPowers := ⟨⟨(1148681618185,1151965608109),(1148681618185,1151965608109)⟩,⟨(47248222482778,47345241975721),(47248222482778,47345241975721)⟩,⟨(0,2),(0,2)⟩,⟨(8127633854997,8134167419388),(8127633854997,8134167419388)⟩,⟨(139146881537959,139242510222785),(139628745387845,139724831270292)⟩⟩

theorem minor300Cell7Weight53 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(584574181/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight53First p hp y hy)
  have boundY : minorWeight p (146947/300000 : ℝ) y (0 : ℝ)≤minorWeight p (146947/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (146947/300000 : ℝ) y,minorWeight_swap p (146947/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(146947/300000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (146947/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight53Data.range (RatInterval.point (146947/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((584574181/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight54Corner0 : MinorBoxPowers := ⟨⟨(2258225739519,2262663144590),(2258225739519,2262663144590)⟩,⟨(2258225739519,2262663144590),(2258225739519,2262663144590)⟩,⟨(45959992962616,46052685446433),(45959992962616,46052685446433)⟩,⟨(3631485984659,3645771719142),(3631485984659,3645771719142)⟩,⟨(149273169117357,149378495141381),(149775038323561,149880849727865)⟩⟩
private theorem minor300Cell7Weight54Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (238579857/10000000000 : ℝ)≤minorWeight p (183647/300000 : ℝ) (183647/300000 : ℝ) (496447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (183647/300000:ℚ))
    (RatInterval.point_contains (183647/300000:ℚ)) (RatInterval.point_contains (496447/300000:ℚ))
  have h0 : (((238579857/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight54Corner0.range
    (RatInterval.point (183647/300000:ℚ)) (RatInterval.point (183647/300000:ℚ))
    (RatInterval.point (496447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight54Corner1 : MinorBoxPowers := ⟨⟨(2258225739519,2262663144590),(2258225739519,2262663144590)⟩,⟨(45959992962616,46052685446433),(45959992962616,46052685446433)⟩,⟨(45959992962616,46052685446433),(45959992962616,46052685446433)⟩,⟨(10133778736648,10134302756465),(10133778736648,10134302756465)⟩,⟨(422914700337253,423328121246337),(424338975504151,424754161340624)⟩⟩
private theorem minor300Cell7Weight54Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (238579857/10000000000 : ℝ)≤minorWeight p (183647/300000 : ℝ) (496447/300000 : ℝ) (496447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (183647/300000:ℚ))
    (RatInterval.point_contains (496447/300000:ℚ)) (RatInterval.point_contains (496447/300000:ℚ))
  have h0 : (((238579857/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight54Corner1.range
    (RatInterval.point (183647/300000:ℚ)) (RatInterval.point (496447/300000:ℚ))
    (RatInterval.point (496447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight54Corner2 : MinorBoxPowers := ⟨⟨(45959992962616,46052685446433),(45959992962616,46052685446433)⟩,⟨(2258225739519,2262663144590),(2258225739519,2262663144590)⟩,⟨(45959992962616,46052685446433),(45959992962616,46052685446433)⟩,⟨(10133778736648,10134302756465),(10133778736648,10134302756465)⟩,⟨(422914700337253,423328121246337),(424338975504151,424754161340624)⟩⟩
private theorem minor300Cell7Weight54Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (238579857/10000000000 : ℝ)≤minorWeight p (496447/300000 : ℝ) (183647/300000 : ℝ) (496447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (496447/300000:ℚ))
    (RatInterval.point_contains (183647/300000:ℚ)) (RatInterval.point_contains (496447/300000:ℚ))
  have h0 : (((238579857/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight54Corner2.range
    (RatInterval.point (496447/300000:ℚ)) (RatInterval.point (183647/300000:ℚ))
    (RatInterval.point (496447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight54Corner3 : MinorBoxPowers := ⟨⟨(45959992962616,46052685446433),(45959992962616,46052685446433)⟩,⟨(45959992962616,46052685446433),(45959992962616,46052685446433)⟩,⟨(45959992962616,46052685446433),(45959992962616,46052685446433)⟩,⟨(28167828211574,28281560990044),(28167828211574,28281560990044)⟩,⟨(799246997572863,800161183796743),(801940329770657,802858301412195)⟩⟩
private theorem minor300Cell7Weight54Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (238579857/10000000000 : ℝ)≤minorWeight p (496447/300000 : ℝ) (496447/300000 : ℝ) (496447/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (496447/300000:ℚ))
    (RatInterval.point_contains (496447/300000:ℚ)) (RatInterval.point_contains (496447/300000:ℚ))
  have h0 : (((238579857/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight54Corner3.range
    (RatInterval.point (496447/300000:ℚ)) (RatInterval.point (496447/300000:ℚ))
    (RatInterval.point (496447/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight54 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (238579857/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight54Corner0Sound p hp) (minor300Cell7Weight54Corner1Sound p hp) (minor300Cell7Weight54Corner2Sound p hp) (minor300Cell7Weight54Corner3Sound p hp)

private def minor300Cell7Weight55Corner0 : MinorBoxPowers := ⟨⟨(2817611552966,2822324006480),(2817611552966,2822324006480)⟩,⟨(5478776703669,5483127503804),(5478776703669,5483127503804)⟩,⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(5294345340155,5307411500791),(5294345340155,5307411500791)⟩,⟨(45574707298926,45592747968916),(45636071318066,45654152307721)⟩⟩
private theorem minor300Cell7Weight55Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (14272767/156250000 : ℝ)≤minorWeight p (65851/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (65851/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((14272767/156250000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight55Corner0.range
    (RatInterval.point (65851/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight55Corner1 : MinorBoxPowers := ⟨⟨(2817611552966,2822324006480),(2817611552966,2822324006480)⟩,⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(7707944909310,7715726494311),(7707944909310,7715726494311)⟩,⟨(84230845836587,84277694177700),(84335190092794,84382123727666)⟩⟩
private theorem minor300Cell7Weight55Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (14272767/156250000 : ℝ)≤minorWeight p (65851/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (65851/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((14272767/156250000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight55Corner1.range
    (RatInterval.point (65851/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight55Corner2 : MinorBoxPowers := ⟨⟨(12430977427095,12434551336777),(12430977427095,12434551336777)⟩,⟨(5478776703669,5483127503804),(5478776703669,5483127503804)⟩,⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(8775363032674,8779807517067),(8775363032674,8779807517067)⟩,⟨(78752340496717,78794759017467),(78824400477104,78866876632990)⟩⟩
private theorem minor300Cell7Weight55Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (14272767/156250000 : ℝ)≤minorWeight p (107451/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (107451/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((14272767/156250000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight55Corner2.range
    (RatInterval.point (107451/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight55Corner3 : MinorBoxPowers := ⟨⟨(12430977427095,12434551336777),(12430977427095,12434551336777)⟩,⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(12763772596919,12775897768140),(12763772596919,12775897768140)⟩,⟨(125263624649811,125346274245612),(125380725181258,125463482630077)⟩⟩
private theorem minor300Cell7Weight55Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (14272767/156250000 : ℝ)≤minorWeight p (107451/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (107451/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((14272767/156250000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight55Corner3.range
    (RatInterval.point (107451/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight55 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (14272767/156250000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight55Corner0Sound p hp) (minor300Cell7Weight55Corner1Sound p hp) (minor300Cell7Weight55Corner2Sound p hp) (minor300Cell7Weight55Corner3Sound p hp)

private def minor300Cell7Weight56Corner0 : MinorBoxPowers := ⟨⟨(5478776703669,5483127503804),(5478776703669,5483127503804)⟩,⟨(5478776703669,5483127503804),(5478776703669,5483127503804)⟩,⟨(12430977427095,12434551336777),(12430977427095,12434551336777)⟩,⟨(6639139458511,6649688177574),(6639139458511,6649688177574)⟩,⟨(41318285967869,41333584266200),(41354502462450,41369823627721)⟩⟩
private theorem minor300Cell7Weight56Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1120139387/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (107451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (107451/100000:ℚ))
  have h0 : (((1120139387/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (107451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight56Corner1 : MinorBoxPowers := ⟨⟨(5478776703669,5483127503804),(5478776703669,5483127503804)⟩,⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(12430977427095,12434551336777),(12430977427095,12434551336777)⟩,⟨(9665807177952,9667080693285),(9665807177952,9667080693285)⟩,⟨(78752340496717,78794759017467),(78824400477104,78866876632990)⟩⟩
private theorem minor300Cell7Weight56Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1120139387/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (107451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (107451/100000:ℚ))
  have h0 : (((1120139387/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (107451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight56Corner2 : MinorBoxPowers := ⟨⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(5478776703669,5483127503804),(5478776703669,5483127503804)⟩,⟨(12430977427095,12434551336777),(12430977427095,12434551336777)⟩,⟨(9665807177952,9667080693285),(9665807177952,9667080693285)⟩,⟨(78752340496717,78794759017467),(78824400477104,78866876632990)⟩⟩
private theorem minor300Cell7Weight56Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1120139387/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (107451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (107451/100000:ℚ))
  have h0 : (((1120139387/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (107451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight56Corner3 : MinorBoxPowers := ⟨⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(16506641460937,16517573429308),(16506641460937,16517573429308)⟩,⟨(12430977427095,12434551336777),(12430977427095,12434551336777)⟩,⟨(14053658853604,14072279846689),(14053658853604,14072279846689)⟩,⟨(125263624649811,125346274245612),(125380725181258,125463482630077)⟩⟩
private theorem minor300Cell7Weight56Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (1120139387/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (107451/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (107451/100000:ℚ))
  have h0 : (((1120139387/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (107451/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight56 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1120139387/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight56Corner0Sound p hp) (minor300Cell7Weight56Corner1Sound p hp) (minor300Cell7Weight56Corner2Sound p hp) (minor300Cell7Weight56Corner3Sound p hp)

private theorem minor300Cell7Weight57First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (52149/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (52149/100000 : ℝ)
  have h2 : (⟨(52149/100000:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (52149/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (348145552023/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11181168196921/2500000000000:ℚ), (2800828807337/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (44724672787684,44813260917392)) (right:=powerIntervalFromScaled (41/25:ℚ) (44724672787684,44813260917392)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11181168196921/2500000000000:ℚ), (11551460781371/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(45976963625739/10000000000000:ℚ), (95368860211/20000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(694480139607/5000000000000:ℚ), (348145552023/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) (right:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5594732004673/10000000000000:ℚ), (5614891463027/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(5045259020339/1250000000000:ℚ), (42089698100827/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (5045259020339/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight57Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((52149/100000 : ℝ)^p+(41/25 : ℝ)^p) (52149/100000 : ℝ) := by
  let v0 : ℝ := (52149/100000 : ℝ)
  have h0 : (⟨(52149/100000:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (52149/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(694480139607/5000000000000:ℚ), (348145552023/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) (right:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(11181168196921/2500000000000:ℚ), (2800828807337/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (44724672787684,44813260917392)) (right:=powerIntervalFromScaled (41/25:ℚ) (44724672787684,44813260917392)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23056816533449/5000000000000:ℚ), (11551460781371/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(47404814792771/10000000000000:ℚ), (95368860211/20000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5594732004673/10000000000000:ℚ), (5614891463027/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(2611870208109/625000000000:ℚ), (42089698100827/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2611870208109/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor300Cell7Weight57Data : MinorBoxPowers := ⟨⟨(1388960279214,1392582208092),(1388960279214,1392582208092)⟩,⟨(1388960279214,1392582208092),(1388960279214,1392582208092)⟩,⟨(44724672787684,44813260917392),(44724672787684,44813260917392)⟩,⟨(2608529261327,2622151286428),(2608529261327,2622151286428)⟩,⟨(134880160694123,134971760258001),(135334819576133,135426846821647)⟩⟩

theorem minor300Cell7Weight57 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(194406003/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight57First p hp y hy)
  have boundY : minorWeight p (52149/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (52149/100000 : ℝ) (52149/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (52149/100000 : ℝ) y,minorWeight_swap p (52149/100000 : ℝ) (52149/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(52149/100000 : ℝ)) unused0 (by simpa using hy.2) (minor300Cell7Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (52149/100000:ℚ)) (RatInterval.point_contains (52149/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor300Cell7Weight57Data.range (RatInterval.point (52149/100000:ℚ)) (RatInterval.point (52149/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((194406003/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private theorem minor300Cell7Weight58First (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (52149/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (52149/100000 : ℝ)
  have h2 : (⟨(52149/100000:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (52149/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(11181168196921/2500000000000:ℚ), (6755215332227/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (44724672787684,44813260917392)) (right:=powerIntervalFromScaled (59/25:ℚ) (134641067101235,135104306644540)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11181168196921/2500000000000:ℚ), (67552153322271/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(45976963625739/10000000000000:ℚ), (8714227778573/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(694480139607/5000000000000:ℚ), (348145552023/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) (right:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5594732004673/10000000000000:ℚ), (5614891463027/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(5045259020339/1250000000000:ℚ), (26766582490499/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (5045259020339/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor300Cell7Weight58Second (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((52149/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (52149/100000 : ℝ)
  have h0 : (⟨(52149/100000:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (52149/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(257/250:ℚ), (129/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1007/250:ℚ), (504/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(694480139607/5000000000000:ℚ), (348145552023/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) (right:=powerIntervalFromScaled (52149/100000:ℚ) (1388960279214,1392582208092)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(694480139607/5000000000000:ℚ), (696291104047/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1427851167031/10000000000000:ℚ), (718572419377/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(11181168196921/2500000000000:ℚ), (2800828807337/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (44724672787684,44813260917392)) (right:=powerIntervalFromScaled (41/25:ℚ) (44724672787684,44813260917392)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(180150981988791/10000000000000:ℚ), (7227482720757/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-89629608425947/5000000000000:ℚ), (-178713837150037/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-178713837150037/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor300Cell7Weight58Data : MinorBoxPowers := ⟨⟨(1388960279214,1392582208092),(1388960279214,1392582208092)⟩,⟨(44724672787684,44813260917392),(44724672787684,44813260917392)⟩,⟨(0,2),(0,2)⟩,⟨(8509748159102,8515072465185),(8509748159102,8515072465185)⟩,⟨(128359607944533,128445118564743),(128788471545290,128874380030669)⟩⟩

theorem minor300Cell7Weight58 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(663376323/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor300Cell7Weight58First p hp y hy)
  have boundY : minorWeight p (52149/100000 : ℝ) y (0 : ℝ)≤minorWeight p (52149/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (52149/100000 : ℝ) y,minorWeight_swap p (52149/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(52149/100000 : ℝ)) unused0 (by simpa using hy.1) (minor300Cell7Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor300Cell7Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (52149/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor300Cell7Weight58Data.range (RatInterval.point (52149/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((663376323/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))

private def minor300Cell7Weight59Corner0 : MinorBoxPowers := ⟨⟨(1775629639495,1779683139912),(1775629639495,1779683139912)⟩,⟨(1775629639495,1779683139912),(1775629639495,1779683139912)⟩,⟨(49997861163077,50104270557460),(49997861163077,50104270557460)⟩,⟨(3083223831773,3097316989688),(3083223831773,3097316989688)⟩,⟨(164753064231344,164873557515079),(165341787027926,165462864880210)⟩⟩
private theorem minor300Cell7Weight59Corner0Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (186339323/10000000000 : ℝ)≤minorWeight p (56549/100000 : ℝ) (56549/100000 : ℝ) (170149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (56549/100000:ℚ))
    (RatInterval.point_contains (56549/100000:ℚ)) (RatInterval.point_contains (170149/100000:ℚ))
  have h0 : (((186339323/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight59Corner0.range
    (RatInterval.point (56549/100000:ℚ)) (RatInterval.point (56549/100000:ℚ))
    (RatInterval.point (170149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight59Corner1 : MinorBoxPowers := ⟨⟨(1775629639495,1779683139912),(1775629639495,1779683139912)⟩,⟨(49997861163077,50104270557460),(49997861163077,50104270557460)⟩,⟨(49997861163077,50104270557460),(49997861163077,50104270557460)⟩,⟨(9609891159688,9611373439387),(9609891159688,9611373439387)⟩,⟨(481373029193592,481859874578824),(483087070174910,483576097579800)⟩⟩
private theorem minor300Cell7Weight59Corner1Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (186339323/10000000000 : ℝ)≤minorWeight p (56549/100000 : ℝ) (170149/100000 : ℝ) (170149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (56549/100000:ℚ))
    (RatInterval.point_contains (170149/100000:ℚ)) (RatInterval.point_contains (170149/100000:ℚ))
  have h0 : (((186339323/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight59Corner1.range
    (RatInterval.point (56549/100000:ℚ)) (RatInterval.point (170149/100000:ℚ))
    (RatInterval.point (170149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight59Corner2 : MinorBoxPowers := ⟨⟨(49997861163077,50104270557460),(49997861163077,50104270557460)⟩,⟨(1775629639495,1779683139912),(1775629639495,1779683139912)⟩,⟨(49997861163077,50104270557460),(49997861163077,50104270557460)⟩,⟨(9609891159688,9611373439387),(9609891159688,9611373439387)⟩,⟨(481373029193592,481859874578824),(483087070174910,483576097579800)⟩⟩
private theorem minor300Cell7Weight59Corner2Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (186339323/10000000000 : ℝ)≤minorWeight p (170149/100000 : ℝ) (56549/100000 : ℝ) (170149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (170149/100000:ℚ))
    (RatInterval.point_contains (56549/100000:ℚ)) (RatInterval.point_contains (170149/100000:ℚ))
  have h0 : (((186339323/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight59Corner2.range
    (RatInterval.point (170149/100000:ℚ)) (RatInterval.point (56549/100000:ℚ))
    (RatInterval.point (170149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor300Cell7Weight59Corner3 : MinorBoxPowers := ⟨⟨(49997861163077,50104270557460),(49997861163077,50104270557460)⟩,⟨(49997861163077,50104270557460),(49997861163077,50104270557460)⟩,⟨(49997861163077,50104270557460),(49997861163077,50104270557460)⟩,⟨(29825329373433,29952417709466),(29825329373433,29952417709466)⟩,⟨(919911808692417,920997802110416),(923183220940037,924273932528613)⟩⟩
private theorem minor300Cell7Weight59Corner3Sound (p : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) :
    (186339323/10000000000 : ℝ)≤minorWeight p (170149/100000 : ℝ) (170149/100000 : ℝ) (170149/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor300Cell7Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (170149/100000:ℚ))
    (RatInterval.point_contains (170149/100000:ℚ)) (RatInterval.point_contains (170149/100000:ℚ))
  have h0 : (((186339323/10000000000:ℚ):ℚ):ℝ)≤(minor300Cell7Weight59Corner3.range
    (RatInterval.point (170149/100000:ℚ)) (RatInterval.point (170149/100000:ℚ))
    (RatInterval.point (170149/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

theorem minor300Cell7Weight59 (p x y z : ℝ) (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (186339323/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor300Cell7Weight59Corner0Sound p hp) (minor300Cell7Weight59Corner1Sound p hp) (minor300Cell7Weight59Corner2Sound p hp) (minor300Cell7Weight59Corner3Sound p hp)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300BernsteinCell7CertifiedGain9 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((5/6:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 9 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 9 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(207553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(207553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1470801653/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(243998309/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1470801653/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(243998309/2000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(207553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1470801653/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(243998309/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1470801653/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(243998309/2000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(207553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(17/10 : ℝ) := by norm_num
    have hPow : 0<(17/10 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(17/10 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(17/10 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((35784191/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(129156029/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((113612691/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(512578447/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((113612691/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(512578447/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(17/20 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight46 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1470801653/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(243998309/2000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1470801653/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(243998309/2000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(207553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(207553/300000:ℚ), (312353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(207553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight45 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1243553403/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1031495059/10000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((113612691/2000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(512578447/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(17/10 : ℝ) := by norm_num
    have hPow : 0<(17/10 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(17/10 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(17/10 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((35784191/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(129156029/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((113612691/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(512578447/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((113612691/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(512578447/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(17/10 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight48 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((113612691/2000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(512578447/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (137447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(17/10 : ℝ) := by norm_num
    have hPow : 0<(17/10 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(17/10 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(17/10 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight47 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((35784191/2500000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(129156029/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((284642461/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((284642461/10000000000:ℚ):ℚ):ℝ)≤(284642461/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((284642461/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((284642461/10000000000:ℚ):ℚ):ℝ)≤(284642461/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(197647/300000:ℚ), (482447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(197647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight49 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((284642461/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((284642461/10000000000:ℚ):ℚ):ℝ)≤(284642461/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell7CertifiedGain10 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((11/12:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 10 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 10 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(202553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(202553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1408913307/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1168656779/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1408913307/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1168656779/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(202553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1408913307/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1168656779/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1408913307/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1168656779/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(202553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(167/100 : ℝ) := by norm_num
    have hPow : 0<(167/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(167/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(167/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((88276237/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(79653947/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((647852501/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(584574181/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((647852501/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(584574181/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(167/200 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight51 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1408913307/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1168656779/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1408913307/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1168656779/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(202553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(202553/300000:ℚ), (317353/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(202553/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight50 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1171112263/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(485703513/5000000000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((647852501/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(584574181/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(167/100 : ℝ) := by norm_num
    have hPow : 0<(167/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(167/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(167/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((88276237/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(79653947/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((647852501/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(584574181/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((647852501/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(584574181/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(167/100 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight53 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((647852501/10000000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(584574181/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (146947/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(167/100 : ℝ) := by norm_num
    have hPow : 0<(167/100 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(167/100 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(167/100 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight52 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((88276237/5000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(79653947/5000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(183647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((238579857/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((238579857/10000000000:ℚ):ℚ):ℝ)≤(238579857/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(183647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((238579857/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((238579857/10000000000:ℚ):ℚ):ℝ)≤(238579857/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(183647/300000:ℚ), (496447/300000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(183647/300000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight54 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((238579857/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((238579857/10000000000:ℚ):ℚ):ℝ)≤(238579857/10000000000 : ℝ)).trans bound)

theorem moving300BernsteinCell7CertifiedGain11 {p t s : ℝ} {X : Triple}
    (hp : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p) (ht : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t)
    (tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X)
    (hkLo : (2205583481/2000000000 : ℝ)≤cyclicRatio p t) (hkHi : cyclicRatio p t≤(43290893/39062500 : ℝ))
    (hs : s∈Icc (0:ℝ) (((1:ℚ):ℚ):ℝ)) (r : Fin 7) (j : Fin 3) :
    let g := blockGain (cyclicRatio p t) r*
      crossGain p (blockRows (cyclicContact t+s • (X-cyclicContact t)) r) j
    if negativeBlock r then g≤(moving300BernsteinCell7CertifiedGain 11 r j:ℝ) else (moving300BernsteinCell7CertifiedGain 11 r j:ℝ)≤g := by
  dsimp only
  let V := blockRows (cyclicContact t+s • (X-cyclicContact t))
  have hTube : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have mag r j := RatInterval.contains_absolute
    (movingTube_block_path ht hTube hs (by decide +kernel) (by decide +kernel) r j)
  fin_cases r <;> fin_cases j
  ·
    let x := |V 0 0|
    let y := |V 0 1|
    let z := |V 0 2|
    have hx : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((44049951/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((44049951/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)).trans g
  ·
    let x := |V 0 0|
    let y := |V 0 2|
    let z := |V 0 1|
    have hx : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((44049951/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((44049951/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)).trans g
  ·
    let x := |V 0 1|
    let y := |V 0 2|
    let z := |V 0 0|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 0 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 0 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 0 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1350421541/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1120139387/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1350421541/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1120139387/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 0|
    let z := |V 1 2|
    have hx : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((44049951/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((44049951/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)).trans g
  ·
    let x := |V 1 0|
    let y := |V 1 2|
    let z := |V 1 1|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1350421541/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1120139387/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1350421541/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1120139387/10000000000 : ℝ)).trans g
  ·
    let x := |V 1 1|
    let y := |V 1 2|
    let z := |V 1 0|
    have hx : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 1 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 1 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 1 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((44049951/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((44049951/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)).trans g
  ·
    let x := |V 2 0|
    let y := |V 2 1|
    let z := |V 2 2|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(41/25 : ℝ) := by norm_num
    have hPow : 0<(41/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(41/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(41/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((215449843/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(194406003/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 0|
    let y := |V 2 2|
    let z := |V 2 1|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((91898091/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(663376323/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 2 1|
    let y := |V 2 2|
    let z := |V 2 0|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 2 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 2 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 2 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((91898091/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(663376323/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 3 0|
    let y := |V 3 1|
    let z := |V 3 2|
    have hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(41/50 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight56 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((1350421541/10000000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p x y z)
    have g : (1205583481/1000000000 : ℝ)*(1120139387/10000000000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((1350421541/10000000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(1120139387/10000000000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 0|
    let z := |V 3 1|
    have hx : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((44049951/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((44049951/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)).trans g
  ·
    let x := |V 3 2|
    let y := |V 3 1|
    let z := |V 3 0|
    have hx : (⟨(65851/100000:ℚ), (107451/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 3 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 3 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 3 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(65851/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight55 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((44049951/400000000:ℚ):ℚ):ℝ)≤(2*cyclicRatio p t-1)*(minorWeight p y x z)
    rw [minorWeight_swap p y x z]
    have g : (1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)≤(2*cyclicRatio p t-1)*minorWeight p x y z :=
      mul_le_mul (by linarith only [hkLo]) bound (by norm_num) (by linarith only [hkLo])
    exact (by norm_num : (((44049951/400000000:ℚ):ℚ):ℝ)≤(1205583481/1000000000 : ℝ)*(14272767/156250000 : ℝ)).trans g
  ·
    let x := |V 4 0|
    let y := |V 4 1|
    let z := |V 4 2|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((91898091/1250000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(663376323/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 0|
    let y := |V 4 2|
    let z := |V 4 1|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(41/25 : ℝ) := by norm_num
    have hPow : 0<(41/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(41/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(41/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((215449843/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(194406003/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 4 2|
    let y := |V 4 1|
    let z := |V 4 0|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 4 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 4 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 4 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((91898091/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(663376323/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 0|
    let z := |V 5 2|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((91898091/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(663376323/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 2|
    let y := |V 5 0|
    let z := |V 5 1|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<y := (show (0:ℝ)<(41/25 : ℝ) by norm_num).trans_le (by simpa using hy.1)
    have hPow : 0<y^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(0 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(0 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight58 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p y x z)≤(((91898091/1250000000:ℚ):ℚ):ℝ)
    rw [minorWeight_swap p y x z]
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(663376323/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 5 1|
    let y := |V 5 2|
    let z := |V 5 0|
    have hx : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 5 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(0:ℚ), (52149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 5 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 5 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<(41/25 : ℝ) := by norm_num
    have hPow : 0<(41/25 : ℝ)^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+(41/25 : ℝ)^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤(41/25 : ℝ)^p := Real.rpow_nonneg (by norm_num) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight57 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (cyclicRatio p t)*(minorWeight p x y z)≤(((215449843/10000000000:ℚ):ℚ):ℝ)
    have g : (cyclicRatio p t)*minorWeight p x y z≤(43290893/39062500 : ℝ)*(194406003/10000000000 : ℝ) :=
      mul_le_mul hkHi bound (div_nonneg
        (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)) (by norm_num)
    exact g.trans (by norm_num)
  ·
    let x := |V 6 0|
    let y := |V 6 1|
    let z := |V 6 2|
    have hx : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(56549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((186339323/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((186339323/10000000000:ℚ):ℚ):ℝ)≤(186339323/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 0|
    let y := |V 6 2|
    let z := |V 6 1|
    have hx : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(56549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((186339323/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((186339323/10000000000:ℚ):ℚ):ℝ)≤(186339323/10000000000 : ℝ)).trans bound)
  ·
    let x := |V 6 1|
    let y := |V 6 2|
    let z := |V 6 0|
    have hx : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains x :=
      RatInterval.contains_of_endpoints (mag 6 1) (by decide +kernel) (by decide +kernel)
    have hy : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains y :=
      RatInterval.contains_of_endpoints (mag 6 2) (by decide +kernel) (by decide +kernel)
    have hz : (⟨(56549/100000:ℚ), (170149/100000:ℚ)⟩ : RatInterval).Contains z :=
      RatInterval.contains_of_endpoints (mag 6 0) (by decide +kernel) (by decide +kernel)
    have hPos : 0<x := (show (0:ℝ)<(56549/100000 : ℝ) by norm_num).trans_le (by simpa using hx.1)
    have hPow : 0<x^p := Real.rpow_pos_of_pos hPos _
    have hMass : 0<x^p+y^p+z^p := by
      have hx0 : 0≤x^p := Real.rpow_nonneg (abs_nonneg _) _
      have hy0 : 0≤y^p := Real.rpow_nonneg (abs_nonneg _) _
      have hz0 : 0≤z^p := Real.rpow_nonneg (abs_nonneg _) _
      linarith only [hPow,hx0,hy0,hz0]
    have bound := minor300Cell7Weight59 p x y z hp hx hy hz hMass
    rw [crossGain_eq_minorWeight]
    change (((186339323/10000000000:ℚ):ℚ):ℝ)≤(1)*(minorWeight p x y z)
    simpa only [one_mul] using (show _≤_ from (by norm_num : (((186339323/10000000000:ℚ):ℚ):ℝ)≤(186339323/10000000000 : ℝ)).trans bound)

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem moving300Cell7Closed {p : ℝ} (hpI : (⟨(757/250:ℚ), (379/125:ℚ)⟩ : RatInterval).Contains p)
    (X : Triple) (hBox : ClosedCyclicBox (6827/10000 : ℝ) (104073/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) X)
    (hMean : averageOffDiagonal X=1) : 0≤tripleDeficit p (cyclicConstant p) X := by
  obtain ⟨t, ht, hMax, hLo, hHi⟩ := contact300Cell7 p hpI
  have hp₂ : 2<p := (show (2:ℝ)<(757/250 : ℝ) by norm_num).trans_le (by simpa using hpI.1)
  have hT : (⟨(85851/100000:ℚ), (87451/100000:ℚ)⟩ : RatInterval).Contains t := by
    constructor
    · simpa using ht.1.le
    · simpa using ht.2.le
  have hTL : (1/2:ℝ)≤t := (show (1/2:ℝ)≤(85851/100000 : ℝ) by norm_num).trans ht.1.le
  have hTU : t<2 := ht.2.trans (by norm_num)
  have tube : MovingTube t (1/5 : ℝ) (9/50 : ℝ) X :=
    movingTube_of_uniform_box hT hBox (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have tubeCast : MovingTube t (((1/5:ℚ):ℚ):ℝ) (((9/50:ℚ):ℚ):ℝ) X := by
    simpa using tube
  have controls := moving300BernsteinCell7CertifiedControls (X-cyclicContact t) (cyclicContact_off_mean hMean t)
  refine movingBernsteinDeficit_nonneg (by decide : 0<12) hp₂
    (by norm_num : (85851/100000 : ℝ)<(87451/100000 : ℝ)) ⟨ht.1.le,ht.2.le⟩ ⟨hTL,hTU.le⟩ hTU hMax X
    (fun i r j ↦ (moving300BernsteinCell7CertifiedGain i r j:ℝ)) (cyclicContact_off_mean hMean t) ?_ ?_
    (by simpa [Rat.cast_div] using controls.1)
    (by simpa [Rat.cast_div] using controls.2.1)
    (by simpa [Rat.cast_div] using controls.2.2)
  · intro s hs r
    exact movingTube_nonzero_along_path hT tubeCast hs
      (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) r
  intro i s hs r j
  fin_cases i
  · exact moving300BernsteinCell7CertifiedGain0 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(0:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain1 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(1:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain2 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(2:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain3 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(3:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain4 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(4:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain5 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(5:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain6 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(6:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain7 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(7:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain8 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(8:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain9 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(9:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain10 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(10:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j
  · exact moving300BernsteinCell7CertifiedGain11 hpI hT tube hLo hHi
      (by constructor
          · exact (by positivity : (0:ℝ)≤(11:ℝ)/12).trans (by simpa using hs.1)
          · have H := hs.2
            norm_num at H ⊢
            linarith only [H]) r j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal

theorem solution {p : ℝ} (ha : (757/250:ℝ)≤p) (hb : p≤(379/125:ℝ)) (X : Triple)
    (box : ClosedCyclicBox (6827/10000) (104073/100000) (41/50) (59/50) X)
    (mean : averageOffDiagonal X = 1) : 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact moving300Cell7Closed ⟨by simpa using ha,by simpa using hb⟩ X box mean

#print axioms solution
