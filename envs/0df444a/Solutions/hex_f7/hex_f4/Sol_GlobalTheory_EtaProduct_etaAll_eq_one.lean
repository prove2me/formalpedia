-- Prove2me | solution 1 for GlobalTheory.EtaProduct.etaAll_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:13:21.543121+00:00
-- url     : https://prove2.me/submissions/9bdf5b32-0ecc-476f-8e2e-36cb01b5fc91

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
import Theorems.hex_b2.hex_c4.Thm_GlobalTheory_EtaProduct_exists_coprime_mul_eq
import Theorems.hex_02.hex_20.Thm_GlobalTheory_EtaProduct_exists_norm_val_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaProduct
open GlobalTheory.Mem.Chr
variable (K : Type) [Field K] [NumberField K] [IsCMField K]
local notation3 "K⁺" => maximalRealSubfield K
variable (hu : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield K)),
  (Ideal.primesOver v.asIdeal (𝓞 K)).ncard = 2 ∨
    ((Ideal.primesOver v.asIdeal (𝓞 K)).ncard = 1 ∧ v.asIdeal.inertiaDegIn (𝓞 K) = 2))
include hu
namespace GlobalTheory.EtaProduct
theorem _root_.solution {m : 𝓞 K⁺} (hm : m ≠ 0)
    (hs : ∀ v : HeightOneSpectrum (𝓞 K⁺), m ∈ v.asIdeal → (aboveF (L := K) K⁺ v).card = 2)
    (hc : ∀ (a : (K⁺)ˣ) (y : 𝓞 K⁺), (a : K⁺) = y → IsCoprime y m → etaAll K a = 1)
    (a : (K⁺)ˣ) : etaAll K a = 1 := by
  have hint : ∀ (a : (K⁺)ˣ) (y : 𝓞 K⁺), (a : K⁺) = y → etaAll K a = 1 := by
    intro a y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact a.ne_zero hy
    obtain ⟨c, hc1, hc2⟩ := exists_norm_val_eq K hu hm hs y hy0
    obtain ⟨y', z, hz0, hy', hz, h⟩ := exists_coprime_mul_eq hm ((a * c⁻¹ : (K⁺)ˣ) : K⁺)
      fun v hv => by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hy, ← hc2 v hv,
          mul_inv_cancel₀ (val_ne_zero v c)]
    have h1 := hc (Units.mk0 (z : K⁺) (RingOfIntegers.coe_ne_zero_iff.mpr hz0)) z rfl hz
    have h2 := hc (a * c⁻¹ * Units.mk0 (z : K⁺) (RingOfIntegers.coe_ne_zero_iff.mpr hz0)) y' h hy'
    rwa [map_mul, map_mul, map_inv, h1, hc1, inv_one, mul_one, mul_one] at h2
  obtain ⟨y, z, hz, hyz⟩ := IsFractionRing.div_surjective (A := 𝓞 K⁺) (a : K⁺)
  have hz0 : (z : K⁺) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hz)
  have h1 := hint (Units.mk0 _ hz0) z rfl
  have h2 := hint (a * Units.mk0 _ hz0) y (by
    rw [Units.val_mul, ← hyz]
    exact div_mul_cancel₀ _ hz0)
  rwa [map_mul, h1, mul_one] at h2
end GlobalTheory.EtaProduct
