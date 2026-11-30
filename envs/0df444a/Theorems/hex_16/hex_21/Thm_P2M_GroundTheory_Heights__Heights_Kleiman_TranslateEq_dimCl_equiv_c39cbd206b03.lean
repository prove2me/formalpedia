-- Prove2me | Theorems.hex_16.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_dimCl_equiv_c39cbd206b03
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_dimCl_equiv_c39cbd206b03
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T01:00:48.435965+00:00
-- url     : https://prove2.me/theorems/1621cfdc-33c0-4a04-a1ca-64fe3c562256
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Translate Eq dim Cl equiv c39cbd206b03: P2 M Ground Theory Heights  Heights Kleiman Translate Eq dim Cl equiv c39cbd206b03
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Translate Eq dim Cl equiv c39cbd206b03 construction uses the P2 M Ground Theory Heights  Heights Kleiman Translate Eq dim Cl equiv c39cbd206b03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/EqZeroOrIsHomogeneousOfMemPolyPiece.lean#L135-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/EqZeroOrIsHomogeneousOfMemPolyPiece.lean#L135-L137

import Mathlib
import Definitions.hex_61.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Objects
import Definitions.hex_83.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoordIdealIsMultiProjPrime
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.TranslateEq
open MvPolynomial
noncomputable section
variable (S : Type) [CommRing S] {N : ℕ} {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_dimCl_equiv_c39cbd206b03 (k : Type) [Field k] [Algebra k Ω] (x : Fin (N + 1) → Ω) :
    IndefiniteRowSideFullHecke.Kleiman.dimCl k x = Kleiman.dimCl k x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«TranslateEq».«dimCl».«equiv» := P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_dimCl_equiv_c39cbd206b03
