-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.den_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:28:08.389573+00:00
-- url     : https://prove2.me/submissions/098179d4-89f9-4a10-bf14-549b06ef7d76

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_b4.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentBoundLevelIdeal
import Theorems.hex_70.hex_76.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_isDist_p
import Theorems.hex_0d.hex_d6.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_C2__19c205b9728f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (P : PhiData O l) {ϖ : O} (hϖ : Irreducible ϖ) {D U₁ U₂ : O⟦X⟧} {x : O} {κ B s₁ : ℕ}
    (hU : D * C x = C (l : O) ^ κ * 1 * U₁ - P.p 1 ^ B * U₂)
    (hC : D ∉ Ideal.span {C ϖ ^ (eO (O := O) l * s₁), P.p 1 ^ B}) :
    (l : O) ^ κ ∣ (l : O) ^ s₁ * x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_contra hnd
  apply hC
  obtain ⟨m, v, hx⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  obtain ⟨e, u, hl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible P.hl0 hϖ
  have he : eO (O := O) l = e := by
    unfold eO
    rw [hl, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, IsDiscreteValuationRing.addVal_eq_zero_of_unit]
    simp
  rw [he]

  have hlt : e * s₁ + m < e * κ := by
    by_contra hle
    push_neg at hle
    apply hnd
    refine ⟨(u : O) ^ s₁ * v * ((u⁻¹ : Oˣ) : O) ^ κ * ϖ ^ (e * s₁ + m - e * κ), ?_⟩
    have h1 : ((u : O) * ((u⁻¹ : Oˣ) : O)) ^ κ = 1 := by rw [Units.mul_inv, one_pow]
    have hpow : ϖ ^ (e * s₁ + m) = ϖ ^ (e * κ) * ϖ ^ (e * s₁ + m - e * κ) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hx, hl]
    linear_combination (-((u : O) ^ s₁ * v * ϖ ^ (e * κ) * ϖ ^ (e * s₁ + m - e * κ))) * h1 +
      ((u : O) ^ s₁ * v) * hpow
  have hd : IsDist (P.p 1 ^ B) := by
    unfold IsDist
    rw [map_pow]
    exact pow_ne_zero _ (P.isDist_p 1)
  rw [← C2' hϖ hd D (e * s₁)]
  refine ⟨C (ϖ ^ (e * κ - m - e * s₁) * ((v⁻¹ : Oˣ) : O) * (u : O) ^ κ) * U₁, m, ?_⟩
  have hvv : C (v : O) * C ((v⁻¹ : Oˣ) : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpow2 : C ϖ ^ (e * κ) = C ϖ ^ m * C ϖ ^ (e * s₁) * C ϖ ^ (e * κ - m - e * s₁) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hx, hl] at hU
  simp only [map_mul, map_pow] at hU ⊢
  have key : C ϖ ^ m * (D - C ϖ ^ (e * s₁) *
      (C ϖ ^ (e * κ - m - e * s₁) * C ((v⁻¹ : Oˣ) : O) * C (u : O) ^ κ * U₁)) =
      P.p 1 ^ B * (-(C ((v⁻¹ : Oˣ) : O)) * U₂) := by
    linear_combination C ((v⁻¹ : Oˣ) : O) * hU - C ϖ ^ m * D * hvv +
      C ((v⁻¹ : Oˣ) : O) * C (u : O) ^ κ * U₁ * hpow2
  rw [key]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
end Formalism.MainNotions.N.FrobeniusPowerSeries
