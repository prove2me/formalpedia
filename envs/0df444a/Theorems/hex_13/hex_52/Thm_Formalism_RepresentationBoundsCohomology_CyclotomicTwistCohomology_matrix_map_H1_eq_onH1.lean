-- Prove2me | Theorems.hex_13.hex_52.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_matrix_map_H1_eq_onH1
-- name    : Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.matrix_map_H1_eq_onH1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:08:06.501896+00:00
-- url     : https://prove2.me/theorems/1352e75b-0129-593f-be8f-2f9f919be081
-- title:
--   Cyclotomic Twist Cohomology: matrix map H1 eq on H1
-- statement:
--   The Cyclotomic Twist Cohomology construction uses the matrix map H1 eq on H1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/MatrixMapH1EqOnH1.lean#L169-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/MatrixMapH1EqOnH1.lean#L169-L175

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial

theorem Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.matrix_map_H1_eq_onH1 {ℓ : ℕ} [Fact ℓ.Prime] {G G' : Type} [Group G] [Group G'] [TopologicalSpace G'] {OC : Type}
    [CommRing OC] [Algebra ℤ_[ℓ] OC] [TopologicalSpace OC] [IsTopologicalRing OC]
    [ContinuousConstSMul ℤ_[ℓ] OC] {actO : G →* (OC ≃ₐ[ℤ_[ℓ]] OC)} {r : ℕ} (S S' : SL actO r)
    (Y : Matrix (Fin r) (Fin r) OC) (p : G' →* G) (h : Inter S S' Y) :
    matrixMapOnH1 S S' Y p = (h.eqMap.comap p).onH := by sorry
