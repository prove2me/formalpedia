-- Prove2me | Theorems.hex_3b.hex_bf.Thm_UpperTheory_embedGL2_diag_mul_unipotent_theta_eq
-- name    : UpperTheory.embedGL2_diag_mul_unipotent_theta_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:07:47.661574+00:00
-- url     : https://prove2.me/theorems/3bbf29b1-e05c-54fa-b105-5d8028e039f9
-- title:
--   Upper Theory: embed GL2 diag mul unipotent theta eq
-- statement:
--   The Upper Theory construction uses the embed GL2 diag mul unipotent theta eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EmbedGL2DiagMulUnipotentThetaEq.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EmbedGL2DiagMulUnipotentThetaEq.lean#L9-L19

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_44.hex_e2.Def_Development_AutomorphicArithmetic_WhittakerHecke_EmbedGL2DiagMulUnipotentThetaEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical

theorem UpperTheory.embedGL2_diag_mul_unipotent_theta_eq :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (y : (A ℚ)ˣ) (x : A ℚ),
        em E (aE y) * gl (nU (D.mkE 0 x)) = nE D ![0, (y : A ℚ) * x] * em E (aE y) := by sorry
