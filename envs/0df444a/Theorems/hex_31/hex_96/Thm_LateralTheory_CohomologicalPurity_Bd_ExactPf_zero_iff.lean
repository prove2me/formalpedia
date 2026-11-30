-- Prove2me | Theorems.hex_31.hex_96.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_zero_iff
-- name    : LateralTheory.CohomologicalPurity.Bd.ExactPf.zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:06.119304+00:00
-- url     : https://prove2.me/theorems/31967cf8-6d8b-5832-ad9b-b6c0705349e0
-- title:
--   Exact Pf: zero iff
-- statement:
--   The Exact Pf construction uses the zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L33-L35

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}

theorem LateralTheory.CohomologicalPurity.Bd.ExactPf.zero_iff {K L : Cx R} {n : ℤ} (m : ℤ) (hm : m + 1 = n) (x : Cocycle K L n) :
    CohomologyClass.mk x = 0 ↔ ∃ e : Cochain K L m, δ m n e = x.1 := by sorry
