-- Prove2me | Theorems.hex_27.hex_63.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_rings_c1ce48b15cc0
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_rings_c1ce48b15cc0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:38.071819+00:00
-- url     : https://prove2.me/theorems/2763c8a5-79b9-5731-ac79-26f856d28fbf
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr rings c1ce48b15cc0: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr rings c1ce48b15cc0 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Frame congr rings c1ce48b15cc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L136-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L136-L146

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
variable {X : Scheme.{0}} {ι : Type}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_rings_c1ce48b15cc0 (U : X.Opens) (f : X ⟶ Spec (.of ℤ)) (R : ι → CommRingCat.{0})
    {c c' : ∀ p, CommRingCat.of ℤ ⟶ R p} (hc : c = c') {G : Scheme.{0}} (t : G ⟶ U)
    (r : ∀ p, G ⟶ pullback f (Spec.map (c p))) (r' : ∀ p, G ⟶ pullback f (Spec.map (c' p)))
    (hr₁ : ∀ p, r p ≫ pullback.fst _ _ = r' p ≫ pullback.fst _ _)
    (hr₂ : ∀ p, r p ≫ pullback.snd _ _ = r' p ≫ pullback.snd _ _)
    (h : ∀ p, t ≫ U.ι = r p ≫ pullback.fst _ _) (h' : ∀ p, t ≫ U.ι = r' p ≫ pullback.fst _ _) :
    GlueFrame U (fun p => pullback f (Spec.map (c p))) (fun _ => pullback.fst _ _) t r h ↔
      GlueFrame U (fun p => pullback f (Spec.map (c' p))) (fun _ => pullback.fst _ _) t r' h' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«GlueFrame».«congr_rings» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_rings_c1ce48b15cc0
