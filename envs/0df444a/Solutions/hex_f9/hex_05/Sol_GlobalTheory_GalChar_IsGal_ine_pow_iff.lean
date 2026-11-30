-- Prove2me | solution 1 for GlobalTheory.GalChar.IsGal.ine_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:30:24.919014+00:00
-- url     : https://prove2.me/submissions/9c55ba4e-396b-4e1d-a3a4-e985e2f1519b

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Theorems.hex_5f.hex_ed.Thm_GlobalTheory_GalChar_exists_unit
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_GalChar_exists_ine
import Theorems.hex_53.hex_b1.Thm_GlobalTheory_GalChar_pow_eq_one_iff_of_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
  {O : Type} [CommRing O] [IsDomain O]
variable [TopologicalSpace O] {art : Ideles E →* Gab E Ω} {κ : FractionRing O →+* Qbar l} {ι : Qbar l ≃+* ℂ}
  {χ : HChar E} {n : (E →+* ℂ) → ℤ} {r : G E Ω →* Oˣ} {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
namespace GlobalTheory.GalChar
namespace IsGal
theorem _root_.solution (ha : IsGlobalArtin art) (h : IsGal art κ ι χ n r)
    (hv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal ∨ n = 0) (hA : IsPlaceOver A v) (m : ℕ) :
    (∀ σ ∈ Ine (F := E) A, r σ ^ m = 1) ↔ ∀ x, IsUnitAt v x → χ.loc v x ^ m = 1 := by
  constructor
  · intro H x hx
    obtain ⟨σ, hσ, e⟩ := exists_ine ha hA hx
    exact (pow_eq_one_iff_of_val (h.loc hv e) m).1 (H σ hσ)
  · intro H σ hσ
    obtain ⟨x, hx, e⟩ := exists_unit ha hA hσ
    exact (pow_eq_one_iff_of_val (h.loc hv e) m).2 (H x hx)
end IsGal
end GlobalTheory.GalChar
