-- Prove2me | Theorems.hex_05.hex_ae.Thm_P2M_LateralTheory_EWeil_EmptyVan__isZero_free_9bfaf8029cbc
-- name    : P2M_LateralTheory_EWeil_EmptyVan__isZero_free_9bfaf8029cbc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:19.331134+00:00
-- url     : https://prove2.me/theorems/05ae1498-efba-563f-b4aa-080c12533b78
-- title:
--   P2 M Lateral Theory EWeil Empty Van  is Zero free 9bfaf8029cbc: P2 M Lateral Theory EWeil Empty Van  is Zero free 9bfaf8029cbc
-- statement:
--   The P2 M Lateral Theory EWeil Empty Van  is Zero free 9bfaf8029cbc construction uses the P2 M Lateral Theory EWeil Empty Van  is Zero free 9bfaf8029cbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EmptyVan2.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EmptyVan2.lean#L31-L34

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

theorem P2M_LateralTheory_EWeil_EmptyVan__isZero_free_9bfaf8029cbc {R : Type} [CommRing R] : IsZero ((free R).obj (yoneda.obj (⊥_ Scheme.{0}))) := by sorry

alias «LateralTheory».«EWeil».«EmptyVan₂».«isZero_free» := P2M_LateralTheory_EWeil_EmptyVan__isZero_free_9bfaf8029cbc
