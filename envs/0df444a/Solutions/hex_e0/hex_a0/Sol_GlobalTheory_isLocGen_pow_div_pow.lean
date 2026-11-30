-- Prove2me | solution 1 for GlobalTheory.isLocGen_pow_div_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:13:40.788136+00:00
-- url     : https://prove2.me/submissions/02d7224d-fea5-4b52-adc2-6dfb10425177

import Mathlib
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_48.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] [NumberField K] {p : HeightOneSpectrum (𝓞 K)} {ca cd : K}
    {A B : FractionalIdeal (𝓞 K)⁰ K} (m n : ℕ) (hA : A ≠ 0) (hB : B ≠ 0) (ha : IsLocGen p ca A) (hb : IsLocGen p cd B) :
    IsLocGen p (ca ^ m / cd ^ n) (A ^ m * (B ^ n)⁻¹) := by
  refine ⟨div_ne_zero (pow_ne_zero _ ha.1) (pow_ne_zero _ hb.1), ?_⟩
  have hsa : FractionalIdeal.spanSingleton (𝓞 K)⁰ ca ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact ha.1
  have hsb : FractionalIdeal.spanSingleton (𝓞 K)⁰ cd ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hb.1
  have hs : FractionalIdeal.spanSingleton (𝓞 K)⁰ (ca ^ m / cd ^ n) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ca ^ m * (FractionalIdeal.spanSingleton (𝓞 K)⁰ cd ^ n)⁻¹ := by
    rw [FractionalIdeal.spanSingleton_pow, FractionalIdeal.spanSingleton_pow, FractionalIdeal.spanSingleton_inv,
      FractionalIdeal.spanSingleton_mul_spanSingleton, div_eq_mul_inv]
  rw [hs, FractionalIdeal.count_mul K p (pow_ne_zero _ hsa) (inv_ne_zero (pow_ne_zero _ hsb)),
    FractionalIdeal.count_mul K p (pow_ne_zero _ hA) (inv_ne_zero (pow_ne_zero _ hB)),
    FractionalIdeal.count_inv, FractionalIdeal.count_inv, FractionalIdeal.count_pow, FractionalIdeal.count_pow,
    FractionalIdeal.count_pow, FractionalIdeal.count_pow, ha.2, hb.2]
end GlobalTheory
