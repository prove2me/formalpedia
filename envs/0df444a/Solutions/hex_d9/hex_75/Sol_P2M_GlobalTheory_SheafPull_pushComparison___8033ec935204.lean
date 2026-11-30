-- Prove2me | solution 1 for P2M_GlobalTheory_SheafPull_pushComparison___8033ec935204
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:55.408663+00:00
-- url     : https://prove2.me/submissions/941d3a89-9e84-4639-86c9-b70b7abf5ad7

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Theorems.hex_0a.hex_0a.Thm_P2M_GlobalTheory_SheafPull_sitePull___e9f696f6870b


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
theorem _root_.solution {S : ShortComplex (AbSheaf Y)} (hS : S.ShortExact)
    (hS' : (S.map (push f)).ShortExact) (n : ℕ) (V : Opens X)
    (x : Sheaf.H'.{w} ((push f).obj S.X₃) n V) :
    pushComparison.{w, w'} f S.X₁ (n + 1) V (δ hS' n V x) =
      δ hS n _ (pushComparison.{w, w'} f S.X₃ n V x) :=
  sitePull_δ _ hS' hS (𝟙 _) n _ x
end GlobalTheory.SheafPull
