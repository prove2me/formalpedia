-- Prove2me | solution 1 for GlobalTheory.UnrEuler.ConjVal.count_conjI
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:19:53.963644+00:00
-- url     : https://prove2.me/submissions/17d255b1-5668-41cd-a714-3d13b9089ce3

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_d1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadraticPowerCharacterSplitPlacesValuesInverse
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompat
import Theorems.hex_90.hex_f5.Thm_GlobalTheory_UnrEuler_ConjVal_count_map
import Theorems.hex_ac.hex_28.Thm_GlobalTheory_UnrEuler_conjI_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} {c : E ≃+* E} (hc : ∀ x, σ x = c x) {v v' : HeightOneSpectrum (𝓞 E)}
    (h : ConjPl c v v') {𝔠 : FractionalIdeal (𝓞 E)⁰ E} (h0 : 𝔠 ≠ 0) :
    FractionalIdeal.count E v' (conjI σ 𝔠) = FractionalIdeal.count E v 𝔠 := by
  obtain ⟨a, J, ha, hJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul 𝔠
  have ha' : Ideal.span {a} ≠ 0 := by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hA := (FractionalIdeal.coeIdeal_ne_zero (K := E)).2 ha'
  have e : ((Ideal.span {a} : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) * 𝔠 = J := by
    rw [hJ, FractionalIdeal.coeIdeal_span_singleton, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
      mul_inv_cancel₀ (by simpa using ha), FractionalIdeal.spanSingleton_one, one_mul]
  have hJ0 : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.1 (e ▸ mul_ne_zero hA h0)
  have h1 := count_map hc h hJ0
  rw [← e, conjI, FractionalIdeal.extended_mul, FractionalIdeal.count_mul E _ hA h0] at h1
  erw [FractionalIdeal.count_mul E _ (conjI_ne_zero σ hA) (conjI_ne_zero σ h0), count_map hc h ha'] at h1
  exact add_left_cancel h1
