-- Prove2me | solution 1 for GlobalTheory.SheafPull.HigherDirectImagesVanish.shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:55:29.686054+00:00
-- url     : https://prove2.me/submissions/d845b576-5506-420a-9a09-864e38b4c0d0

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
open GlobalTheory
open GlobalTheory.SheafPull
open SheafLES Flasque
variable {X Y : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)]
variable (f : Y ⟶ X)
variable {f}
omit [HasExt.{w} (AbSheaf X)]
namespace GlobalTheory.SheafPull
namespace HigherDirectImagesVanish
theorem _root_.solution {S : ShortComplex (AbSheaf Y)} (hS : S.ShortExact)
    (h : HigherDirectImagesVanish.{w'} f S.X₁) : (S.map (push f)).ShortExact :=
  shortExact_map_push f hS (h.epi hS)
end HigherDirectImagesVanish
end GlobalTheory.SheafPull
