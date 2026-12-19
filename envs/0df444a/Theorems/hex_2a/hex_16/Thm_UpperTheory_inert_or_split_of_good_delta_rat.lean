-- Prove2me | Theorems.hex_2a.hex_16.Thm_UpperTheory_inert_or_split_of_good_delta_rat
-- name    : UpperTheory.inert_or_split_of_good_delta_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:15:27.052816+00:00
-- url     : https://prove2.me/theorems/2a16b4ae-f695-5aa4-bbde-53a26cb5f69e
-- title:
--   Upper Theory: inert or split of good delta rat
-- statement:
--   The Upper Theory construction uses the inert or split of good delta rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/InertOrSplitOfGoodDeltaRat.lean#L180-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/InertOrSplitOfGoodDeltaRat.lean#L180-L186

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_46.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_PlaceAe
import Definitions.hex_e0.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_InertOrSplitOfGoodDeltaRat
import Theorems.hex_72.hex_33.Thm_Formalism_FrobeniusOrbits_Discr_finrank_two
import Theorems.hex_17.hex_8e.Thm_GlobalTheory_LocGL_IrrGL_inert_of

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

theorem UpperTheory.inert_or_split_of_good_delta_rat :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (v : H.P ℚ), H.Gd D.δ v →
          (∃ w : H.P E, w.under (𝓞 ℚ) = v ∧ H.Inert D v w) ∨
          (∃ w w' : H.P E, w ≠ w' ∧ w.under (𝓞 ℚ) = v ∧ w'.under (𝓞 ℚ) = v ∧ H.SplitAt v w ∧ H.SplitAt v w' ∧
            ∀ w'' : H.P E, w''.under (𝓞 ℚ) = v → w'' = w ∨ w'' = w') := by sorry
