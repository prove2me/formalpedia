-- Prove2me | Theorems.hex_33.hex_01.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_exact2
-- name    : LateralTheory.CohomologicalPurity.Bd.ExactPf.exact2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:24.213169+00:00
-- url     : https://prove2.me/theorems/3301ac84-9179-5b40-ae1a-8fa78a7dd09a
-- title:
--   Exact Pf: exact2
-- statement:
--   The Exact Pf construction uses the exact2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L78-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L78-L102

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

theorem LateralTheory.CohomologicalPurity.Bd.ExactPf.exact2 {i : A ⟶ B} {l r : B ⟶ D} (h : Good i l r I) (n : ℤ) (d) (hd : IsDelta i l r I n d) :
    Function.Exact (hpb i I n) d := by sorry
