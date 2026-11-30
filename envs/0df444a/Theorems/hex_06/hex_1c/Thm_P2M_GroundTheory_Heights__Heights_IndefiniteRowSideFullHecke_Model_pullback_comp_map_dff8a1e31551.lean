-- Prove2me | Theorems.hex_06.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pullback_comp_map_dff8a1e31551
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pullback_comp_map_dff8a1e31551
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:29:21.542484+00:00
-- url     : https://prove2.me/theorems/061c663f-671d-4ee8-83f5-2f72465ff7c5
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model pullback comp map dff8a1e31551: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model pullback comp map dff8
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model pullback comp map dff8a1e31551 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model pullback comp map dff8a1e31551 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L89-L96

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {X : Scheme.{0}} {ι : Type} (U : X.Opens) (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pullback_comp_map_dff8a1e31551 {G A D : Scheme.{0}} (ψ : G ⟶ A) (r : A ⟶ D) {M N : D.Modules}
    (x : M ⟶ N) : (Scheme.Modules.pullback (ψ ≫ r)).map x =
      (Scheme.Modules.pullbackComp ψ r).inv.app M ≫
        (Scheme.Modules.pullback ψ).map ((Scheme.Modules.pullback r).map x) ≫
          (Scheme.Modules.pullbackComp ψ r).hom.app N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«pullback_comp_map» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pullback_comp_map_dff8a1e31551
