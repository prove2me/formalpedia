-- Prove2me | solution 1 for GroundTheory.Global.artinLocalLog_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:09.013484+00:00
-- url     : https://prove2.me/submissions/668f4613-8ee3-4493-ac21-9f2316abc307

import Mathlib
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Theorems.hex_b1.hex_09.Thm_GroundTheory_Global_cosetAverage_character
import Theorems.hex_2a.hex_79.Thm_GroundTheory_Global_norm_absNorm_cpow_neg_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)
open Classical
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    artinLocalLog K L (fun g ↦ (χ g : ℂ)) s v =
      if ∀ σ ∈ (placeAbove (L := L) v).asIdeal.inertia Gal(L/K), χ σ = 1 then
        -Complex.log (1 - χ (arithFrobAt (𝓞 K) Gal(L/K) (placeAbove (L := L) v).asIdeal) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
      else 0 := by
  have hterm : ∀ m, artinTerm K L (fun g ↦ (χ g : ℂ)) s v m =
      if ∀ σ ∈ (placeAbove (L := L) v).asIdeal.inertia Gal(L/K), χ σ = 1 then
        (χ (arithFrobAt (𝓞 K) Gal(L/K) (placeAbove (L := L) v).asIdeal) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ m / m
      else 0 := fun m ↦ by
    rw [artinTerm, localAverage, cosetAverage_character]
    split_ifs
    · rw [map_pow, Units.val_pow_eq_pow_val, mul_pow]
    · rw [zero_mul, zero_div]
  rw [artinLocalLog, tsum_congr hterm]
  split_ifs
  · refine (Complex.hasSum_taylorSeries_neg_log ?_).tsum_eq
    rw [norm_mul, norm_coe_apply_eq_one, one_mul]
    exact norm_absNorm_cpow_neg_lt_one v hs
  · exact tsum_zero
end GroundTheory.Global
