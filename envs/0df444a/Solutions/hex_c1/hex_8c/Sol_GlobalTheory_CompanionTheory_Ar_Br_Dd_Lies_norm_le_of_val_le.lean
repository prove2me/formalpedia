-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.Lies.norm_le_of_val_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:21:40.978992+00:00
-- url     : https://prove2.me/submissions/d40ea735-24f7-4fe1-803c-c0bafa8c61fd

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
namespace Lies
theorem _root_.solution {κ : K →+* ℂ_[p]} {la : HeightOneSpectrum (𝓞 K)} (h : Lies κ la) {a b : K}
    (hb : b ≠ 0) (hv : la.valuation K a ≤ la.valuation K b) : ‖κ a‖ ≤ ‖κ b‖ := by
  have h0 : 0 < la.valuation K b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  have h1 : la.valuation K (a / b) ≤ 1 := by rwa [map_div₀, div_le_one₀ h0]
  have h2 := (h _).1 h1
  rwa [map_div₀, norm_div, div_le_one₀ (norm_pos_iff.2 ((map_ne_zero κ).2 hb))] at h2
end Lies
end GlobalTheory.CompanionTheory.Ar.Br.Dd
