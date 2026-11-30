-- Prove2me | Theorems.hex_45.hex_7a.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_incl_cancel
-- name    : LateralTheory.CohomologicalPurity.Thom.GeoPf.incl_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:43.019118+00:00
-- url     : https://prove2.me/theorems/457a395f-519e-5445-b1c2-ab8428d96022
-- title:
--   Geo Pf: incl cancel
-- statement:
--   The Geo Pf construction uses the incl cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L53-L60

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.GeoPf

theorem LateralTheory.CohomologicalPurity.Thom.GeoPf.incl_cancel {N : ℕ} {U : Scheme.{0}} {J : Type} [Category J] (F G : J ⥤ Vec N 1 U)
    (h : F ⋙ Vec.incl N U = G ⋙ Vec.incl N U) : F = G := by sorry
