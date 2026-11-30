-- Prove2me | solution 1 for GlobalTheory.SheafPull.pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:59:17.739289+00:00
-- url     : https://prove2.me/submissions/19977049-1d7e-4e8c-8c9f-d0940c2ec31c

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Theorems.hex_3b.hex_69.Thm_GlobalTheory_SheafPull_res_sitePull
import Theorems.hex_75.hex_72.Thm_GlobalTheory_SheafPull_sitePull_map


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
namespace GlobalTheory.SheafPull
theorem _root_.solution {F : AbSheaf X} {G : AbSheaf Y} (φ : F ⟶ (push f).obj G) (n : ℕ)
    {V : Opens X} {W : Opens Y} (i : W ⟶ (Opens.map f).obj V) (x : Sheaf.H'.{w} F n V) :
    pull.{w, w'} f φ n i x = res G n i (pushComparison.{w, w'} f G n V (map φ n V x)) := by
  rw [sitePull_map, res_sitePull, Category.comp_id, Category.comp_id]
end GlobalTheory.SheafPull
