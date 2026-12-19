-- Prove2me | Theorems.hex_17.hex_d9.Thm_UpperTheory_blockDiagonal_eq_leviEmbedding
-- name    : UpperTheory.blockDiagonal_eq_leviEmbedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:50:54.331635+00:00
-- url     : https://prove2.me/theorems/17d90599-2965-5f1d-a115-ffb338119694
-- title:
--   Upper Theory: block Diagonal eq levi Embedding
-- statement:
--   The Upper Theory construction uses the block Diagonal eq levi Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/BlockDiagonalEqLeviEmbedding.lean#L6-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/BlockDiagonalEqLeviEmbedding.lean#L6-L57

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
import Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin GlobalTheory.LFun Formalism.UG Formalism.UG.P
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.blockDiagonal_eq_leviEmbedding :
    ∀ (R : Type) [CommRing R] (r s : ℕ) (x : GL (Fin r) R) (y : GL (Fin s) R), UpperTheory.V.Af.Fin.blk x y = lev R r s (x, y) := by sorry
