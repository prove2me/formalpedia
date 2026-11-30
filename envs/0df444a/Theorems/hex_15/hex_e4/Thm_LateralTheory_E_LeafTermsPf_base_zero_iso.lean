-- Prove2me | Theorems.hex_15.hex_e4.Thm_LateralTheory_E_LeafTermsPf_base_zero_iso
-- name    : LateralTheory.E.LeafTermsPf.base_zero_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:18.373009+00:00
-- url     : https://prove2.me/theorems/15e48775-94e2-5606-b708-54f0dbadfcb3
-- title:
--   Leaf Terms Pf: base zero iso
-- statement:
--   The Leaf Terms Pf construction uses the base zero iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L98-L100

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]
variable {Y X : Scheme.{0}} (f : Y ⟶ X)

theorem LateralTheory.E.LeafTermsPf.base_zero_iso : IsIso (WidePullback.base (fun _ : Fin 0 => f)) := by sorry
