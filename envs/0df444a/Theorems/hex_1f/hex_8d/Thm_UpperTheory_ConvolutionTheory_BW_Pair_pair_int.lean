-- Prove2me | Theorems.hex_1f.hex_8d.Thm_UpperTheory_ConvolutionTheory_BW_Pair_pair_int
-- name    : UpperTheory.ConvolutionTheory.BW.Pair.pair_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:54:47.653531+00:00
-- url     : https://prove2.me/theorems/1f8dd315-94a0-5afc-9fe5-34664b029761
-- title:
--   Pair: pair int
-- statement:
--   The Pair construction uses the pair int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/ContinuousLev.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/ContinuousLev.lean#L56-L69

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_44.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeightBlockEmbeddingLe
import Definitions.hex_d7.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousConstantTerm
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermLeviRationalLeftInvariant
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasModerateGrowthConstantTerm
import Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_Phase_pair_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core (qht)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Pair
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}

theorem UpperTheory.ConvolutionTheory.BW.Pair.pair_int {F ψ : AdelicGLn.AdelicGL E r → ℂ} (hF : AutomorphicForm.IsLeftInvariant F)
    (hψl : AutomorphicForm.IsLeftInvariant ψ) (hFc : Continuous F) (hψc : Continuous ψ) {B C : ℝ} {N : ℕ}
    (h : ∀ x : normOneGL E r, ‖F x‖ ≤ B * AutomorphicForm.height (x : AdelicGLn.AdelicGL E r) ^ N)
    (hψ : ∀ x : normOneGL E r, ‖ψ x‖ * qht x ^ N ≤ C) :
    Integrable (fun y : RightCosetSpace (rationalGLOne E r) =>
      F ((Quotient.out y : normOneGL E r) : AdelicGLn.AdelicGL E r) *
        starRingEnd ℂ (ψ ((Quotient.out y : normOneGL E r) : AdelicGLn.AdelicGL E r)))
      (quotientMeasure (rationalGLOne E r) (mu1 E r)) := by sorry
