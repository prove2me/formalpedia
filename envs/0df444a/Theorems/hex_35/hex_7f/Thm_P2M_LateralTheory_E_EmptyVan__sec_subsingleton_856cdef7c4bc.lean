-- Prove2me | Theorems.hex_35.hex_7f.Thm_P2M_LateralTheory_E_EmptyVan__sec_subsingleton_856cdef7c4bc
-- name    : P2M_LateralTheory_E_EmptyVan__sec_subsingleton_856cdef7c4bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:12.492132+00:00
-- url     : https://prove2.me/theorems/357f7788-e1e9-5e3a-a2ac-509f91613c3f
-- title:
--   P2 M Lateral Theory E Empty Van  sec subsingleton 856cdef7c4bc: P2 M Lateral Theory E Empty Van  sec subsingleton 856cdef7c4bc
-- statement:
--   The P2 M Lateral Theory E Empty Van  sec subsingleton 856cdef7c4bc construction uses the P2 M Lateral Theory E Empty Van  sec subsingleton 856cdef7c4bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyVan2.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyVan2.lean#L8-L16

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

theorem P2M_LateralTheory_E_EmptyVan__sec_subsingleton_856cdef7c4bc {R : Type} [CommRing R] (G : Shv R) (X : Scheme.{0}) [IsEmpty X] :
    Subsingleton (G.obj.obj (op X)) := by sorry

alias «LateralTheory».«E».«EmptyVan₂».«sec_subsingleton» := P2M_LateralTheory_E_EmptyVan__sec_subsingleton_856cdef7c4bc
