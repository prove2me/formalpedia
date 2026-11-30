-- Prove2me | Theorems.hex_1a.hex_61.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_cyc_i
-- name    : LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.cyc_i
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:53.340827+00:00
-- url     : https://prove2.me/theorems/1a610434-d7a7-5d90-b9ae-180df15c40ec
-- title:
--   Hom Loc Pf: cyc i
-- statement:
--   The Hom Loc Pf construction uses the cyc i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L33-L36

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.cyc_i (K : PCx R) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (y) : Cyc K n T (((K.iCycles n).app T).hom y) := by sorry
