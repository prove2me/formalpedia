-- Prove2me | solution 1 for GlobalTheory.SheafPull.pushEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:08:31.160047+00:00
-- url     : https://prove2.me/submissions/257c82fe-c391-4066-8b31-1eac41c3e90f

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
namespace GlobalTheory.SheafPull
theorem _root_.solution {G : AbSheaf Y} (h : HigherDirectImagesVanish.{w'} f G) (n : ℕ)
    (V : Opens X) (x : Sheaf.H'.{w} ((push f).obj G) n V) :
    pushEquiv.{w, w'} h n V x = pushComparison.{w, w'} f G n V x := rfl
end GlobalTheory.SheafPull
