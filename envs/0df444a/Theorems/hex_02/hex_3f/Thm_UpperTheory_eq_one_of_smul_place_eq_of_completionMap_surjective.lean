-- Prove2me | Theorems.hex_02.hex_3f.Thm_UpperTheory_eq_one_of_smul_place_eq_of_completionMap_surjective
-- name    : UpperTheory.eq_one_of_smul_place_eq_of_completionMap_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:27:03.957363+00:00
-- url     : https://prove2.me/theorems/023f2e59-4a34-5061-b601-c382bd59d4e3
-- title:
--   Upper Theory: eq one of smul place eq of completion Map surjective
-- statement:
--   The Upper Theory construction uses the eq one of smul place eq of completion Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/EqOneOfSmulPlaceEqOfCompletionMapSurjective.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/EqOneOfSmulPlaceEqOfCompletionMapSurjective.lean#L9-L22

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f1.hex_52.Def_Development_AutomorphicArithmetic_AdelicQuotients_EqOneOfSmulPlaceEqOfCompletionMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing

theorem UpperTheory.eq_one_of_smul_place_eq_of_completionMap_surjective :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (q : HeightOneSpectrum (𝓞 F)) (w : PlacesOver E q), Function.Surjective (completionMap q w.1) →
        ∀ σ : E ≃ₐ[F] E, σ • w = w → σ = 1 := by sorry
