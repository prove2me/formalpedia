-- Prove2me | Theorems.hex_28.hex_28.Thm_GlobalTheory_GalChar_sideIso_true
-- name    : GlobalTheory.GalChar.sideIso_true
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:18.486126+00:00
-- url     : https://prove2.me/theorems/2828bcf6-b339-5353-bda3-294d12e1706d
-- title:
--   Gal Char: side Iso true
-- statement:
--   The Gal Char construction uses the side Iso true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertialOrderFifteenCharAuxiliaryPrimeSpec.lean#L189-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertialOrderFifteenCharAuxiliaryPrimeSpec.lean#L189-L189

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
omit [TopologicalSpace O]

theorem GlobalTheory.GalChar.sideIso_true (ι : Qbar l ≃+* ℂ) : sideIso ι true = ι := by sorry
