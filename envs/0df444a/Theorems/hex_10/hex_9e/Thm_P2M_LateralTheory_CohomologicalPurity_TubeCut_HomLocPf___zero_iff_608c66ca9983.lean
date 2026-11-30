-- Prove2me | Theorems.hex_10.hex_9e.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___zero_iff_608c66ca9983
-- name    : P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___zero_iff_608c66ca9983
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:19.701132+00:00
-- url     : https://prove2.me/theorems/109e6fda-1730-4143-a76b-dc91a8e7be3b
-- title:
--   P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf   zero iff 608c66ca9983: P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf   zero iff 608c66ca9983
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf   zero iff 608c66ca9983 construction uses the P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf   zero iff 608c66ca9983 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L38-L52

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

theorem P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___zero_iff_608c66ca9983 (K : PCx R) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (y) :
    ((K.homologyπ n).app T).hom y = 0 ↔ Bdy K n T (((K.iCycles n).app T).hom y) := by sorry

alias «LateralTheory».«CohomologicalPurity».«TubeCut».«HomLocPf».«π_zero_iff» := P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___zero_iff_608c66ca9983
