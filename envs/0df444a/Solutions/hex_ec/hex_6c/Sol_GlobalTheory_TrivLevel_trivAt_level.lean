-- Prove2me | solution 1 for GlobalTheory.TrivLevel.trivAt_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:40:37.417678+00:00
-- url     : https://prove2.me/submissions/e13c5412-a946-4f77-bfc4-4d78f858eccb

import Mathlib
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_98.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LevelDvdBadN
import Theorems.hex_4b.hex_64.Thm_GlobalTheory_TrivLevel_badN_pos_iff
import Theorems.hex_d3.hex_0b.Thm_GlobalTheory_TrivLevel_coprime_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TrivLevel
namespace GlobalTheory.TrivLevel
theorem _root_.solution : ∀ (D : D7) (T : Full D), LawsFull T → (0 < badN D ↔ 0 ∉ D.host.levelPrimes) ∧ ∀ j, InR D j → ∀ (n m : ℕ) (Λ : GenLat D.host.E m), Λ.TrivAt (badN D) → Λ.TrivAt (T.dδ j n).l₂.M := by
  intro D T hF
  refine ⟨badN_pos_iff D, fun j hj n m Λ ⟨k, hk, h1, h2⟩ => ⟨k, coprime_level T hF j hj n hk, h1, h2⟩⟩
end GlobalTheory.TrivLevel
