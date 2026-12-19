-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R.Cc2.int_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T19:29:35.684129+00:00
-- url     : https://prove2.me/submissions/4414197b-c358-4dec-ae50-f53f11af336a

import Definitions.hex_74.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_SumSatUnit
import Definitions.hex_42.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_Decomp
import Definitions.hex_7e.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_PartBOfDecomposition
import Definitions.hex_38.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_SymmetricAdjointFrobenius_QuadOf
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Definitions.hex_6d.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_ClassChar2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_CuspRep_ParLaws_valuation_le_one_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R
open UpperTheory.ConvolutionTheory.R.Cc2
namespace UpperTheory.ConvolutionTheory.R.Cc2
theorem _root_.solution {M Ω : Type} [Field M] [NumberField M] [Field Ω] [Algebra M Ω] (A : ValuationSubring Ω) (x : 𝓞 M) :
    A.valuation (algebraMap M Ω x) ≤ 1 := by
  have hi : IsIntegral ℤ (algebraMap M Ω x) := x.isIntegral_coe.algebraMap
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := Ω)).1 (hi.tower_top (A := A))
  rw [A.valuation_le_one_iff, ← hy]
  exact y.2
end UpperTheory.ConvolutionTheory.R.Cc2
