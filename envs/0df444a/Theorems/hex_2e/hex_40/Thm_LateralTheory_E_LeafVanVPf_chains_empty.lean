-- Prove2me | Theorems.hex_2e.hex_40.Thm_LateralTheory_E_LeafVanVPf_chains_empty
-- name    : LateralTheory.E.LeafVanVPf.chains_empty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:54.750759+00:00
-- url     : https://prove2.me/theorems/2e40c1db-88cb-48dc-b989-b673daf6707e
-- title:
--   Leaf Van VPf: chains empty
-- statement:
--   The Leaf Van VPf construction uses the chains empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanVPf.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanVPf.lean#L25-L33

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
import Definitions.hex_a2.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanVPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanVPf

theorem LateralTheory.E.LeafVanVPf.chains_empty (R : Type) [CommRing R] (X : Scheme.{0}) [IsEmpty X] (n : ℤ) :
    IsZero (((chains R).obj (sch.obj X)).X n) := by sorry
