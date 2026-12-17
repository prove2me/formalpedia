-- Prove2me | Theorems.hex_3a.hex_27.Thm_GlobalTheory_EtaleCompletionRadical_isReduced_adicCompletion_tensor_residueField
-- name    : GlobalTheory.EtaleCompletionRadical.isReduced_adicCompletion_tensor_residueField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:11:09.019449+00:00
-- url     : https://prove2.me/theorems/3a27a33e-2be7-5f7a-b838-273be9a065f4
-- title:
--   Etale Completion Radical: is Reduced adic Completion tensor residue Field
-- statement:
--   The Etale Completion Radical construction uses the is Reduced adic Completion tensor residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedAdicCompletionTensorResidueField.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedAdicCompletionTensorResidueField.lean#L73-L81

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEtaleOfIsEtaleCompletion
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedEquationPullbackEtaleOverAffineSpace
import Definitions.hex_1f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeomRegFibAdicCompletionOfEssFiniteTypeInt
import Definitions.hex_6c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QeRingOfFiniteTypeInt
import Definitions.hex_d0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedAdicCompletionTensorResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory GlobalTheory.EtaleCompletionRadical
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.EtaleCompletionRadical.isReduced_adicCompletion_tensor_residueField (A : Type) [CommRing A] [IsLocalRing A]
    [Algebra.EssFiniteType ℤ A] (P : Ideal A) [P.IsPrime] :
    _root_.IsReduced (AdicCompletion (maximalIdeal A) A ⊗[A] P.ResidueField) := by sorry
