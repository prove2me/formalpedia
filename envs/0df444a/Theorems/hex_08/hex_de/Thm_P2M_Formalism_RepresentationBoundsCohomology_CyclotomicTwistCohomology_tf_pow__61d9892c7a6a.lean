-- Prove2me | Theorems.hex_08.hex_de.Thm_P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_tf_pow__61d9892c7a6a
-- name    : P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_tf_pow__61d9892c7a6a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:06:55.585947+00:00
-- url     : https://prove2.me/theorems/08ded32b-b42a-59a4-a2ca-7cff8e79727a
-- title:
--   P2 M Formalism Representation Bounds Cohomology Cyclotomic Twist Cohomology tf pow  61d9892c7a6a: P2 M Formalism Representation Bounds Cohomology Cyclotomic Twist Cohomology tf pow  61d9892c7a6a
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology Cyclotomic Twist Cohomology tf pow  61d9892c7a6a construction uses the P2 M Formalism Representation Bounds Cohomology Cyclotomic Twist Cohomology tf pow  61d9892c7a6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/LevelOneComputationZero.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/LevelOneComputationZero.lean#L24-L31

import Definitions.hex_62.hex_cd.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForScalarTwist
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Definitions.hex_9d.hex_26.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_LevelOneComputationZero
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

theorem P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_tf_pow__61d9892c7a6a {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℤ_[ℓ] V]
    (h : ∀ x : V, (ℓ : ℤ_[ℓ]) • x = 0 → x = 0) (n : ℕ) (x : V) (hx : ((ℓ : ℤ_[ℓ]) ^ n) • x = 0) : x = 0 := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«CyclotomicTwistCohomology».«tf_pow'» := P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_tf_pow__61d9892c7a6a
