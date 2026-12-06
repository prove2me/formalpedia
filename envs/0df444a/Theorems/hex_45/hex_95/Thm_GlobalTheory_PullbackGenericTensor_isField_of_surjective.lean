-- Prove2me | Theorems.hex_45.hex_95.Thm_GlobalTheory_PullbackGenericTensor_isField_of_surjective
-- name    : GlobalTheory.PullbackGenericTensor.isField_of_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:52.01331+00:00
-- url     : https://prove2.me/theorems/45954596-39c7-5388-ad0e-2e1f34921760
-- title:
--   Pullback Generic Tensor: is Field of surjective
-- statement:
--   The Pullback Generic Tensor construction uses the is Field of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPullbackResidueField.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPullbackResidueField.lean#L12-L18

import Mathlib
import Definitions.hex_10.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzero
import Definitions.hex_97.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPullbackResidueField
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.PullbackGenericTensor

theorem GlobalTheory.PullbackGenericTensor.isField_of_surjective {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (φ : A →+* B) (hφ : Function.Surjective φ) (hA : IsField A) : IsField B := by sorry
