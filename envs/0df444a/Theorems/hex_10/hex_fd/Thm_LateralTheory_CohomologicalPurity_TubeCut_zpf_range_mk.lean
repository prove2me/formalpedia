-- Prove2me | Theorems.hex_10.hex_fd.Thm_LateralTheory_CohomologicalPurity_TubeCut_zpf_range_mk
-- name    : LateralTheory.CohomologicalPurity.TubeCut.zpf_range_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:30:37.54943+00:00
-- url     : https://prove2.me/theorems/10fda53c-5b50-4b18-b2ff-1b0f003de13e
-- title:
--   Tube Cut: zpf range mk
-- statement:
--   The Tube Cut construction uses the zpf range mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZPf.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZPf.lean#L44-L49

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_03.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.zpf_range_mk {A : Type} [CommRing A] (J : Ideal A) :
    Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) =
      PrimeSpectrum.zeroLocus (J : Set A) := by sorry
