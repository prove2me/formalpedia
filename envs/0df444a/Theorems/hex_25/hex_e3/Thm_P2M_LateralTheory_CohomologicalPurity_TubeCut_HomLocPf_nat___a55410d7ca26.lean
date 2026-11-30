-- Prove2me | Theorems.hex_25.hex_e3.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_nat___a55410d7ca26
-- name    : P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_nat___a55410d7ca26
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:59.220846+00:00
-- url     : https://prove2.me/theorems/25e33879-6002-5f4f-8902-ed78f4c316bc
-- title:
--   P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf nat   a55410d7ca26: P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf nat   a55410d7ca26
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf nat   a55410d7ca26 construction uses the P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf nat   a55410d7ca26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L59-L62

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

theorem P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_nat___a55410d7ca26 (K : PCx R) (n : ℕ) {T U : Scheme.{0}ᵒᵖ} (g : T ⟶ U) (y) :
    ((K.homology n).map g).hom (((K.homologyπ n).app T).hom y) = ((K.homologyπ n).app U).hom (((K.cycles n).map g).hom y) := by sorry

alias «LateralTheory».«CohomologicalPurity».«TubeCut».«HomLocPf».«nat_π» := P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_nat___a55410d7ca26
