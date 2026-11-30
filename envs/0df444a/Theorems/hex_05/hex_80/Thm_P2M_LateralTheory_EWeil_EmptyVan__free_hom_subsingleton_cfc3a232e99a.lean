-- Prove2me | Theorems.hex_05.hex_80.Thm_P2M_LateralTheory_EWeil_EmptyVan__free_hom_subsingleton_cfc3a232e99a
-- name    : P2M_LateralTheory_EWeil_EmptyVan__free_hom_subsingleton_cfc3a232e99a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:21.047461+00:00
-- url     : https://prove2.me/theorems/058047ca-a5b5-47aa-957d-ef415a22c23c
-- title:
--   P2 M Lateral Theory EWeil Empty Van  free hom subsingleton cfc3a232e99a: P2 M Lateral Theory EWeil Empty Van  free hom subsingleton cfc3a232e99a
-- statement:
--   The P2 M Lateral Theory EWeil Empty Van  free hom subsingleton cfc3a232e99a construction uses the P2 M Lateral Theory EWeil Empty Van  free hom subsingleton cfc3a232e99a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EmptyVan2.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EmptyVan2.lean#L17-L29

import Definitions.hex_0c.hex_1c.Def_Development_EtaleCohomology_WeilConjectures_PurityCut
import Definitions.hex_e8.hex_ca.Def_Development_EtaleCohomology_WeilConjectures_EmptyVan2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.EmptyVan₂

theorem P2M_LateralTheory_EWeil_EmptyVan__free_hom_subsingleton_cfc3a232e99a {R : Type} [CommRing R] (G : Shv R) :
    Subsingleton ((free R).obj (yoneda.obj (⊥_ Scheme.{0})) ⟶ G) := by sorry

alias «LateralTheory».«EWeil».«EmptyVan₂».«free_hom_subsingleton» := P2M_LateralTheory_EWeil_EmptyVan__free_hom_subsingleton_cfc3a232e99a
