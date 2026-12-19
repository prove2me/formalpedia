-- Prove2me | Theorems.hex_0f.hex_78.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_Wo_rot_pi
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.Wo_rot_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:57:49.522918+00:00
-- url     : https://prove2.me/theorems/0f78274f-302b-577e-91ee-aa2eb39cdce2
-- title:
--   Nz: Wo rot pi
-- statement:
--   The Nz construction uses the Wo rot pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/IdeleNormEmbeddingNegOneReal.lean#L197-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/IdeleNormEmbeddingNegOneReal.lean#L197-L209

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_9e.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_SplitA
import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_IdeleNormEmbeddingNegOneReal
import Theorems.hex_e7.hex_06.Thm_GroundTheory_Automorphic_FourierWhittaker_mem_vecLattice
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder
open UpperTheory.ConvolutionTheory.RankTwoDescent
open GroundTheory.Automorphic.FourierWhittaker (vecLattice mem_vecLattice)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
variable {E : Type} [Field E] [NumberField E]

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.Wo_rot_pi [IsTotallyComplex E] (D : Dat ℚ E) (ω : HChar ℚ) {φ : GL (Fin 2) (A E) → ℂ}
    (hc : ∀ z g, φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((ω.1 (ideleNorm ℚ E z) : ℂˣ) : ℂ) * φ g) (a : (A ℚ)ˣ) (t : ℝ) :
    Wo D φ (em E (aE a * rot (t + Real.pi))) = Wo D φ (em E (aE a * rot t)) := by sorry
