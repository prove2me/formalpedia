-- Prove2me | Theorems.hex_42.hex_d7.Thm_LateralTheory_CohomologicalPurity_PurProjPf_HsCast_fgt
-- name    : LateralTheory.CohomologicalPurity.PurProjPf.HsCast_fgt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:43:25.898132+00:00
-- url     : https://prove2.me/theorems/42d78260-6104-5fee-8cac-445e4d2cb763
-- title:
--   Pur Proj Pf: Hs Cast fgt
-- statement:
--   The Pur Proj Pf construction uses the Hs Cast fgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurProjPf.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurProjPf.lean#L24-L26

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_3d.hex_b1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActNatPf
import Definitions.hex_bb.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurProjPf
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
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurProjPf
open PurPf

theorem LateralTheory.CohomologicalPurity.PurProjPf.HsCast_fgt {q : ℕ} {P : Arrow Spc} {N N' I I' : ℤ} (hN : N = N') (hI : I = I') (x : Hs q P N I) :
    Hs.fgt q P N' I' (HsCast hN hI x) = Ht.cast hN hI (Hs.fgt q P N I x) := by sorry
