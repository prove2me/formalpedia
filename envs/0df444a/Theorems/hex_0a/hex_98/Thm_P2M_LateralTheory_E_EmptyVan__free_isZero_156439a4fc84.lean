-- Prove2me | Theorems.hex_0a.hex_98.Thm_P2M_LateralTheory_E_EmptyVan__free_isZero_156439a4fc84
-- name    : P2M_LateralTheory_E_EmptyVan__free_isZero_156439a4fc84
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:57.966157+00:00
-- url     : https://prove2.me/theorems/0a98f877-1b31-5f89-8703-077aeb1b4f2b
-- title:
--   P2 M Lateral Theory E Empty Van  free is Zero 156439a4fc84: P2 M Lateral Theory E Empty Van  free is Zero 156439a4fc84
-- statement:
--   The P2 M Lateral Theory E Empty Van  free is Zero 156439a4fc84 construction uses the P2 M Lateral Theory E Empty Van  free is Zero 156439a4fc84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyVan2.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyVan2.lean#L18-L28

import Definitions.hex_8b.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_CoverPf
import Definitions.hex_4a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_EmptyVan2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EmptyVan₂

theorem P2M_LateralTheory_E_EmptyVan__free_isZero_156439a4fc84 {R : Type} [CommRing R] (X : Scheme.{0}) [IsEmpty X] :
    IsZero ((free R).obj (yoneda.obj X)) := by sorry

alias «LateralTheory».«E».«EmptyVan₂».«free_isZero» := P2M_LateralTheory_E_EmptyVan__free_isZero_156439a4fc84
