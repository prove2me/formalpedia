-- Prove2me | Theorems.hex_12.hex_4a.Thm_P2M_GroundTheory_Heights__Theta_matForm_one_c4a344954c49
-- name    : P2M_GroundTheory_Heights__Theta_matForm_one_c4a344954c49
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:24:02.31923+00:00
-- url     : https://prove2.me/theorems/124a303b-7eb9-5b45-85f2-91dbb17cd25c
-- title:
--   P2 M Ground Theory Heights  Theta mat Form one c4a344954c49: P2 M Ground Theory Heights  Theta mat Form one c4a344954c49
-- statement:
--   The P2 M Ground Theory Heights  Theta mat Form one c4a344954c49 construction uses the P2 M Ground Theory Heights  Theta mat Form one c4a344954c49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L128-L131

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Module Matrix NumberField IsDedekindDomain TensorProduct GroundTheory.Automorphic
set_option linter.unusedSectionVars false
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

theorem P2M_GroundTheory_Heights__Theta_matForm_one_c4a344954c49 (R : Type*) {A : Type*} [Field R] [CommRing A] [Algebra R A]
    [Algebra.IsQuadraticExtension R A] {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → A) :
    matForm R (1 : Matrix ι ι A) x y = ∑ i, conj R A (x i) * y i := by sorry

alias «GroundTheory».«Heights₂».«Theta».«matForm_one» := P2M_GroundTheory_Heights__Theta_matForm_one_c4a344954c49
