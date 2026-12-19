-- Prove2me | Theorems.hex_0d.hex_76.Thm_UpperTheory_lseries_summable_sq_coeff_of_four_lt_re
-- name    : UpperTheory.lseries_summable_sq_coeff_of_four_lt_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:04:14.073296+00:00
-- url     : https://prove2.me/theorems/0d7658c1-9cf0-5cac-989a-3ab5b5f86962
-- title:
--   Upper Theory: lseries summable sq coeff of four lt re
-- statement:
--   The Upper Theory construction uses the lseries summable sq coeff of four lt re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LseriesSummableSqCoeffOfFourLtRe.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LseriesSummableSqCoeffOfFourLtRe.lean#L10-L15

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_1c.hex_9c.Def_Development_AutomorphicArithmetic_WhittakerHecke_LseriesSummableSqCoeffOfFourLtRe
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.lseries_summable_sq_coeff_of_four_lt_re :
    ∀ (N : ℕ) (s : ℂ), 4 < s.re → LSeriesSummable (sqN N) s := by sorry
