-- Prove2me | Theorems.hex_38.hex_8a.Thm_GlobalTheory_GalOne_ClassConj_coefficientField_reading_at_embedding_prod
-- name    : GlobalTheory.GalOne.ClassConj.coefficientField_reading_at_embedding_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:38:53.402246+00:00
-- url     : https://prove2.me/theorems/388ad536-0c18-5062-9e35-eb1aeca80adf
-- title:
--   Class Conj: coefficient Field reading at embedding prod
-- statement:
--   The Class Conj construction uses the coefficient Field reading at embedding prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorSixth.lean#L148-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorSixth.lean#L148-L181

import Mathlib
import Definitions.hex_d0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrAtEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormPeriodRelation
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaCharacterUnramified
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaAtOfIsEtaConj
import Definitions.hex_ff.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormSqOfMulConjEqDifferentIdeal
import Definitions.hex_37.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingConjugateOscillatorSixth
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne
open GlobalTheory GlobalTheory.GalOne GlobalTheory.GalOne.ClassConj
open Formalism.L2.JoinChr Formalism.L2.Host
variable {D : D7}

theorem GlobalTheory.GalOne.ClassConj.coefficientField_reading_at_embedding_prod {LL : Type} [Field LL] (f : LL →+* ℂ) (c : (AE D)ˣ →* Circle) (x : (AE D)ˣ)
    (P : Finset (HeightOneSpectrum (𝓞 D.host.E))) (xs : HeightOneSpectrum (𝓞 D.host.E) → (AE D)ˣ)
    (δ : HeightOneSpectrum (𝓞 D.host.E) → ℤ) (hc : c x = ∏ Q ∈ P, c (xs Q) ^ δ Q) (y : HeightOneSpectrum (𝓞 D.host.E) → LL)
    (hy : ∀ Q ∈ P, f (y Q) = ((c (xs Q) : Circle) : ℂ) * (((Real.sqrt (Ideal.absNorm Q.asIdeal : ℝ))⁻¹ : ℝ) : ℂ))
    (N : ℕ) (hN : (N : ℚ) = ∏ Q ∈ P, (Ideal.absNorm Q.asIdeal : ℚ) ^ (δ Q).natAbs) :
    f (∏ Q ∈ P, y Q ^ (-δ Q) * (Ideal.absNorm Q.asIdeal : LL) ^ ((((δ Q).natAbs : ℤ) - δ Q) / 2).toNat) =
      ((c x : Circle) : ℂ)⁻¹ * ((Real.sqrt (N : ℝ) : ℝ) : ℂ) := by sorry
