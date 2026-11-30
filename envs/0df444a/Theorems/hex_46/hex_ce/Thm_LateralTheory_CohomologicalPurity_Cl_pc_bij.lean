-- Prove2me | Theorems.hex_46.hex_ce.Thm_LateralTheory_CohomologicalPurity_Cl_pc_bij
-- name    : LateralTheory.CohomologicalPurity.Cl.pc_bij
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:52.696877+00:00
-- url     : https://prove2.me/theorems/46ce293d-a8f3-5ad0-aa9f-f276bf2ae3f8
-- title:
--   Cl: pc bij
-- statement:
--   The Cl construction uses the pc bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L75-L82

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
variable {q : ℕ} {X : Scheme.{0}} {U : X.Opens}

theorem LateralTheory.CohomologicalPurity.Cl.pc_bij (p : Pc U) (n i : ℤ) :
    Function.Bijective (Hs.pull q (opnMap p.j.isoOpensRange.hom p.V _ (pc_le p)) n i) := by sorry
