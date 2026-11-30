-- Prove2me | Theorems.hex_0f.hex_e4.Thm_GlobalTheory_isUnit_of_isUnit_one_tmul_residueField
-- name    : GlobalTheory.isUnit_of_isUnit_one_tmul_residueField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:03.886535+00:00
-- url     : https://prove2.me/theorems/0fe447a6-108b-5437-931b-cbc273881005
-- title:
--   Global Theory: is Unit of is Unit one tmul residue Field
-- statement:
--   The Global Theory construction uses the is Unit of is Unit one tmul residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEquivalenceFiniteEtaleBaseChangeResidueField.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEquivalenceFiniteEtaleBaseChangeResidueField.lean#L37-L44

import Mathlib
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing Polynomial TensorProduct

theorem GlobalTheory.isUnit_of_isUnit_one_tmul_residueField (R : Type*) {B : Type*} [CommRing R]
    [IsLocalRing R] [CommRing B] [Algebra R B] [Module.Finite R B] {x : B}
    (hx : IsUnit ((1 : ResidueField R) ⊗ₜ[R] x)) : IsUnit x := by sorry
