-- Prove2me | Theorems.hex_34.hex_a0.Thm_GlobalTheory_BCT_TrKer_forms_le_range
-- name    : GlobalTheory.BCT.TrKer.forms_le_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:47:58.632686+00:00
-- url     : https://prove2.me/theorems/34a04fcc-10bb-5a5a-83d9-4bdadb8ab923
-- title:
--   Tr Ker: forms le range
-- statement:
--   The Tr Ker construction uses the forms le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAutFormsWeightLevelLeTensorRange.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAutFormsWeightLevelLeTensorRange.lean#L175-L179

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_02.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroWeightTensorIntertwiningAutRepStatement
import Definitions.hex_e5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanInfinitePlacesWeightRepresentationEqTopStatement
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDefiniteUnitaryRationalPointFiniteAndInfinStatement
import Definitions.hex_d9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAutFormsWeightLevelLeTensorRange
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TrKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.TrKer.forms_le_range : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n → ∀ (S : Set (Pl E)), IsSection S → ∀ (lam : InfinitePlace E → DomWeight n) (K' : ∀ w : Pl E, Subgroup (UL n w)), IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → forms S lam K' ≤ LinearMap.range (Phi S lam K') := by sorry
