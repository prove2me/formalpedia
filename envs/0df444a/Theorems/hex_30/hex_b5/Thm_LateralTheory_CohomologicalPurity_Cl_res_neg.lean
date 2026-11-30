-- Prove2me | Theorems.hex_30.hex_b5.Thm_LateralTheory_CohomologicalPurity_Cl_res_neg
-- name    : LateralTheory.CohomologicalPurity.Cl.res_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:01.611481+00:00
-- url     : https://prove2.me/theorems/30b53849-2025-5e25-821f-7a1d8eaad58a
-- title:
--   Cl: res neg
-- statement:
--   The Cl construction uses the res neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescOSepPf.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescOSepPf.lean#L37-L38

import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Definitions.hex_4f.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescOSepPf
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

theorem LateralTheory.CohomologicalPurity.Cl.res_neg (q : ℕ) (i : ℤ) : ∀ s < 0, IsZero ((res _ (tw q i)).X s) := by sorry
