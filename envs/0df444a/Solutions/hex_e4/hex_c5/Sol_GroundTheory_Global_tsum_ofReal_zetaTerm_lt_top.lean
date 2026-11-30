-- Prove2me | solution 1 for GroundTheory.Global.tsum_ofReal_zetaTerm_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:06.780568+00:00
-- url     : https://prove2.me/submissions/a392936b-4c14-4b9e-93c2-8a05da1d4661

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_03.hex_55.Thm_GroundTheory_Global_zetaWeight_nonneg
import Theorems.hex_39.hex_fc.Thm_GroundTheory_Global_zetaWeight_add
import Theorems.hex_1b.hex_9d.Thm_GroundTheory_Global_idealOfExponents_injOn
import Theorems.hex_80.hex_ff.Thm_GroundTheory_Global_zetaWeight_eq_absNorm
import Theorems.hex_a6.hex_28.Thm_GroundTheory_Global_summable_absNorm_rpow_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
namespace GroundTheory.Global
theorem _root_.solution (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {σ : ℝ} (hσ : 1 < σ) :
    ∑' n, ENNReal.ofReal (zetaTerm L σ n) < ∞ := by
  classical
  set m := countFinsupp L
  set S : Set (HeightOneSpectrum (𝓞 K) →₀ ℤ) := {k | ∀ v, 0 ≤ k v}
  have key : ∀ k, zetaTerm L σ (k + m) = zetaWeight σ m * S.indicator (zetaWeight σ) k := by
    intro k
    have hiff : (∀ v, FractionalIdeal.count K v (L : FractionalIdeal (𝓞 K)⁰ K) ≤ (k + m) v) ↔
        k ∈ S := by
      refine forall_congr' fun v ↦ ?_
      have : (k + m) v = k v + FractionalIdeal.count K v (L : FractionalIdeal (𝓞 K)⁰ K) := rfl
      rw [this]
      omega
    unfold zetaTerm
    rw [Set.indicator_apply]
    split_ifs with h1 h2 h2
    · rw [zetaWeight_add, mul_comm]
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rw [mul_zero]
  have h1 : ∑' n, ENNReal.ofReal (zetaTerm L σ n) =
      ENNReal.ofReal (zetaWeight σ m) *
        ∑' k, S.indicator (fun k ↦ ENNReal.ofReal (zetaWeight σ k)) k := by
    rw [← (Equiv.addRight m).tsum_eq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    show ENNReal.ofReal (zetaTerm L σ (k + m)) = _
    rw [key, ENNReal.ofReal_mul (zetaWeight_nonneg _ _)]
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, ENNReal.ofReal_zero]
  rw [h1]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [← tsum_subtype S]
  have hinj : Function.Injective fun k : S ↦ idealOfExponents (k : HeightOneSpectrum (𝓞 K) →₀ ℤ) :=
    fun k l h ↦ Subtype.ext (idealOfExponents_injOn k.2 l.2 h)
  have hle : ∑' k : S, ENNReal.ofReal (zetaWeight σ (k : HeightOneSpectrum (𝓞 K) →₀ ℤ)) ≤
      ∑' I : Ideal (𝓞 K), ENNReal.ofReal (((Ideal.absNorm I : ℝ) ^ σ)⁻¹) := by
    refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun I ↦ ENNReal.ofReal (((Ideal.absNorm I : ℝ) ^ σ)⁻¹)))
    rw [zetaWeight_eq_absNorm k.2]
  refine hle.trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun I ↦ by positivity) (summable_absNorm_rpow_inv hσ)]
  exact ENNReal.ofReal_lt_top
end GroundTheory.Global
