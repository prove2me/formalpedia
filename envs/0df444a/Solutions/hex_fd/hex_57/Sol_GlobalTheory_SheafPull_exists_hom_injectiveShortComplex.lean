-- Prove2me | solution 1 for GlobalTheory.SheafPull.exists_hom_injectiveShortComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:28.364733+00:00
-- url     : https://prove2.me/submissions/00e46527-ca4f-405e-9264-430b7dfcb96f

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Theorems.hex_27.hex_51.Thm_GlobalTheory_SheafPull_injective_push
import Theorems.hex_5c.hex_fb.Thm_GlobalTheory_Flasque_injectiveShortComplex_shortExact
import Theorems.hex_25.hex_c1.Thm_P2M_GlobalTheory_Flasque_exists_hom____eq_9f8583d26737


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
variable {X Y Z : TopCat.{u}}
namespace GlobalTheory.SheafPull
theorem _root_.solution (f : Y ⟶ X) {F : AbSheaf X} {G : AbSheaf Y}
    (φ : F ⟶ (push f).obj G) :
    ∃ ψ : injectiveShortComplex F ⟶ (injectiveShortComplex G).map (push f), ψ.τ₁ = φ :=
  have : Injective ((injectiveShortComplex G).map (push f)).X₂ :=
    injective_push f (Injective.under G)
  exists_hom_τ₁_eq (T := (injectiveShortComplex G).map (push f))
    (injectiveShortComplex_shortExact F) φ
end GlobalTheory.SheafPull
