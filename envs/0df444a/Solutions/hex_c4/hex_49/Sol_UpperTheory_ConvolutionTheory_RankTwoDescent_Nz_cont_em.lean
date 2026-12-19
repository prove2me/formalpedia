-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.cont_em
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:04:49.716231+00:00
-- url     : https://prove2.me/submissions/0df7c0c8-8dea-4248-beae-150f5fd78442

import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_IdeleNormEmbeddingNegOneReal
import Definitions.hex_c2.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NzCont
import Theorems.hex_c5.hex_f4.Thm_GroundTheory_Global_AdeleBaseChange_continuous_adeleMap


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
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
variable {E : Type} [Field E] [NumberField E]
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
theorem _root_.solution : Continuous (em E) :=
  Continuous.units_map _ (Continuous.matrix_map continuous_id AdeleBaseChange.continuous_adeleMap)
end UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
