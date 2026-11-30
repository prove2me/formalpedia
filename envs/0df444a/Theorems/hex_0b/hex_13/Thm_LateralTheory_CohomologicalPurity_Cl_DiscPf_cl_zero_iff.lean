-- Prove2me | Theorems.hex_0b.hex_13.Thm_LateralTheory_CohomologicalPurity_Cl_DiscPf_cl_zero_iff
-- name    : LateralTheory.CohomologicalPurity.Cl.DiscPf.cl_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:41.773306+00:00
-- url     : https://prove2.me/theorems/0b1399e2-7637-5cff-b0eb-40e80f8065fe
-- title:
--   Disc Pf: cl zero iff
-- statement:
--   The Disc Pf construction uses the cl zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscPf.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscPf.lean#L67-L83

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
import Definitions.hex_f1.hex_7a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.DiscPf
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.Cl.DiscPf.cl_zero_iff {K : Cx R} {n : ℤ} (P : PSh) (a : (free R).obj P ⟶ K.X n) (ha : a ≫ K.d n (n + 1) = 0) :
    cl K n P a = 0 ↔ ∃ b, b ≫ K.d (n - 1) n = a := by sorry
