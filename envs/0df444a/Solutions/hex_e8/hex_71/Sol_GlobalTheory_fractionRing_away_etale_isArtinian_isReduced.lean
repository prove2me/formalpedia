-- Prove2me | solution 1 for GlobalTheory.fractionRing_away_etale_isArtinian_isReduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:35:43.904887+00:00
-- url     : https://prove2.me/submissions/f8d6518c-24f9-479f-84db-9b323770a0b4

import Mathlib
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReduced
import Theorems.hex_b2.hex_7e.Thm_GlobalTheory_total_fractions_isArtinian_isReduced
import Theorems.hex_a3.hex_88.Thm_GlobalTheory_isReduced_algebra_of_smooth_of_isNoetherianRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B) (A' : Type) [CommRing A'] [Algebra B A'] [Algebra.Etale B A'], IsArtinianRing (FractionRing (Localization.Away (algebraMap B A' f))) ∧ IsReduced (FractionRing (Localization.Away (algebraMap B A' f))) := by
  intro B _ _ f A' _ _ _
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing B A'
  have : IsReduced A' := GlobalTheory.isReduced_algebra_of_smooth_of_isNoetherianRing B A'
  have : IsNoetherianRing (Localization.Away (algebraMap B A' f)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (algebraMap B A' f)) _ inferInstance
  have : IsReduced (Localization.Away (algebraMap B A' f)) := inferInstance
  exact total_fractions_isArtinian_isReduced _
end GlobalTheory
