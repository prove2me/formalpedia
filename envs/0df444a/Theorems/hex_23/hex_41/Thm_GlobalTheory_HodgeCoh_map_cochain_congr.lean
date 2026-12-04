-- Prove2me | Theorems.hex_23.hex_41.Thm_GlobalTheory_HodgeCoh_map_cochain_congr
-- name    : GlobalTheory.HodgeCoh.map_cochain_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:41:28.233954+00:00
-- url     : https://prove2.me/theorems/23414768-d44b-5d54-8c7f-f887af56064f
-- title:
--   Hodge Coh: map cochain congr
-- statement:
--   The Hodge Coh construction uses the map cochain congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean#L27-L31

import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory
universe v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]

theorem GlobalTheory.HodgeCoh.map_cochain_congr (M : C ⥤ ModuleCat.{0} R) (f : CatH.Cn M 0) {t t' : ComposableArrows C 0}
    (h : t = t') {Y : C} (u : t.obj (Fin.last 0) ⟶ Y) (u' : t'.obj (Fin.last 0) ⟶ Y) (hu : HEq u u') :
    (M.map u).hom (f t) = (M.map u').hom (f t') := by sorry
