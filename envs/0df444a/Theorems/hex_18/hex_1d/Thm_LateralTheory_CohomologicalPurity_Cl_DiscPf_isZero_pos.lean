-- Prove2me | Theorems.hex_18.hex_1d.Thm_LateralTheory_CohomologicalPurity_Cl_DiscPf_isZero_pos
-- name    : LateralTheory.CohomologicalPurity.Cl.DiscPf.isZero_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:41.401628+00:00
-- url     : https://prove2.me/theorems/181d48fe-3cab-5e83-bed5-c064094428f8
-- title:
--   Disc Pf: is Zero pos
-- statement:
--   The Disc Pf construction uses the is Zero pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscPf.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscPf.lean#L15-L17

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

theorem LateralTheory.CohomologicalPurity.Cl.DiscPf.isZero_pos (P : PSh) (j : ℤ) (hj : 0 < j) : IsZero ((Cd R P).X j) := by sorry
