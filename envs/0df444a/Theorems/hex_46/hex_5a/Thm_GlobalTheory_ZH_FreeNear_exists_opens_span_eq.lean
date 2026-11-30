-- Prove2me | Theorems.hex_46.hex_5a.Thm_GlobalTheory_ZH_FreeNear_exists_opens_span_eq
-- name    : GlobalTheory.ZH.FreeNear.exists_opens_span_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:25:31.128949+00:00
-- url     : https://prove2.me/theorems/465a7db0-76c5-500f-aeba-962af47f24d2
-- title:
--   Free Near: exists opens span eq
-- statement:
--   The Free Near construction uses the exists opens span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBasisLatticeNear.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBasisLatticeNear.lean#L136-L141

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FreeNear
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)

theorem GlobalTheory.ZH.FreeNear.exists_opens_span_eq {J I : Type} [Fintype I] (b : I → J → Ω) (V : Set (J → Ω)) (hV : V.Finite)
    (hb : Set.range b ⊆ V) (z : M.Z) (hz : ∀ v ∈ V, v ∈ Submodule.span (M.O z) (Set.range b)) :
    ∃ W : M.Z.Opens, z ∈ W ∧ ∀ x ∈ W, Submodule.span (M.O x) V = Submodule.span (M.O x) (Set.range b) := by sorry
