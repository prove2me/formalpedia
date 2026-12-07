-- Prove2me | Theorems.hex_3f.hex_72.Thm_GlobalTheory_HoweR_SubQuot_Rel_sum
-- name    : GlobalTheory.HoweR.SubQuot.Rel.sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:14:21.88199+00:00
-- url     : https://prove2.me/theorems/3f72f7a2-74d3-5650-8c0a-088c81943f4a
-- title:
--   Rel: sum
-- statement:
--   The Rel construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedHighestWeightVectorQuadraticSubquot.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedHighestWeightVectorQuadraticSubquot.lean#L110-L117

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_ec.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPieceBoundedWeightsOfQuadraticStatement
import Definitions.hex_8b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHWOfFd
import Definitions.hex_19.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHighestWeightLiftModStableSubspaceStatement
import Definitions.hex_53.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameBlockIffIsLeft
import Definitions.hex_dd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceComapInjectiveIntertStatement
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
import Definitions.hex_96.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemISupInfWeightSubmoduleOfDiagonalStable
import Definitions.hex_2f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedHighestWeightVectorQuadraticSubquot
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.SubQuot
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (N N' : Submodule ℂ V)
variable {N N'}

theorem GlobalTheory.HoweR.SubQuot.Rel.sum {κ : Type} (s : Finset κ) {T : κ → Module.End ℂ V} {T' : κ → Module.End ℂ (N' ⧸ below N N')}
    (h : ∀ i, Rel N N' (T i) (T' i)) : Rel N N' (∑ i ∈ s, T i) (∑ i ∈ s, T' i) := by sorry
