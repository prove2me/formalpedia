-- Prove2me | Theorems.hex_42.hex_ac.Thm_LateralTheory_E_GluePf_sec_sub
-- name    : LateralTheory.E.GluePf.sec_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:25:14.551149+00:00
-- url     : https://prove2.me/theorems/42ac2ffd-c18d-5954-b6ed-b75b5ccb2aed
-- title:
--   Glue Pf: sec sub
-- statement:
--   The Glue Pf construction uses the sec sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L8-L22

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf

theorem LateralTheory.E.GluePf.sec_sub {R : Type} [CommRing R] (F : Shv R) (X : Scheme.{0}) [IsEmpty X] : Subsingleton (Sec F X) := by sorry
