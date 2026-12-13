-- Prove2me | solution 2 for GlobalTheory.SheafPull.pushEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:06:10.812572+00:00
-- url     : https://prove2.me/submissions/df4b2a63-70ed-4bfc-ab86-57bf2ecee7f6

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
theorem solution {G : AbSheaf Y} (h : HigherDirectImagesVanish.{w'} f G) (n : ℕ)
    (V : Opens X) (x : Sheaf.H'.{w} ((push f).obj G) n V) :
    pushEquiv.{w, w'} h n V x = pushComparison.{w, w'} f G n V x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pushEquiv; try unfold pushComparison; first | rfl | simp_all | ring | omega | grind | aesop)
