-- Prove2me | solution 1 for GlobalTheory.AdmChars.valuation_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:57:47.247495+00:00
-- url     : https://prove2.me/submissions/2114da7e-4687-4ee2-b6ff-29b59008ef17

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_98.hex_33.Thm_GlobalTheory_AdmChars_valuation_int_eq_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.AdmChars
theorem _root_.solution {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω} (hA : IsPlaceOver A v) {α : E}
    (h : v.valuation E α = 1) : A.valuation (algebraMap E Ω α) = 1 := by
  obtain ⟨n, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer α h.le
  have hd : (d : 𝓞 E) ∉ v.asIdeal := d.2
  have hn : n ∉ v.asIdeal := by
    have h1 : v.valuation E (algebraMap (𝓞 E) E d) = 1 :=
      le_antisymm (v.valuation_le_one _) (not_lt.1 ((v.valuation_lt_one_iff_mem _).not.2 hd))
    rw [← v.valuation_lt_one_iff_mem (K := E), not_lt]
    change 1 ≤ v.valuation E (algebraMap (𝓞 E) E n)
    rw [← e, map_mul, h, h1, one_mul]
  have h2 := valuation_int_eq_one hA hn
  have h3 := valuation_int_eq_one hA hd
  have e' : α * ((d : 𝓞 E) : E) = (n : E) := e
  rwa [← e', map_mul, map_mul, h3, mul_one] at h2
end GlobalTheory.AdmChars
