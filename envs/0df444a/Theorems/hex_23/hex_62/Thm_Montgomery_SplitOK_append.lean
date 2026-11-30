-- Prove2me | Theorems.hex_23.hex_62.Thm_Montgomery_SplitOK_append
-- name    : Montgomery.SplitOK.append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:44:10.658861+00:00
-- url     : https://prove2.me/theorems/23624e69-af44-53ec-a03f-49b6e1fbd71e
-- title:
--   Split OK: append
-- statement:
--   The Split OK construction uses the append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L105-L112
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L105-L112

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.SplitOK.append {v : V} {j : Fin r} {𝒜₁ 𝒜₂ : List ((Fin r → V) × ℝ)}
    {ℬ₁ ℬ₂ : List (V × V × ℝ)} (h₁ : SplitOK G part v j 𝒜₁ ℬ₁)
    (h₂ : SplitOK G part v j 𝒜₂ ℬ₂) : SplitOK G part v j (𝒜₁ ++ 𝒜₂) (ℬ₁ ++ ℬ₂) := by sorry
