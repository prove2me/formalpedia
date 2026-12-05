-- Prove2me | Theorems.hex_41.hex_4f.Thm_GlobalTheory_T_jetMap_coeffSpace_of_jetStepPartitionTriples
-- name    : GlobalTheory.T.jetMap_coeffSpace_of_jetStepPartitionTriples
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:36:33.15881+00:00
-- url     : https://prove2.me/theorems/414f2178-47ea-5dc0-b21f-2859492c181f
-- title:
--   T: jet Map coeff Space of jet Step Partition Triples
-- statement:
--   The T construction uses the jet Map coeff Space of jet Step Partition Triples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMapCoeffSpaceOfJetStepPartitionTriplesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMapCoeffSpaceOfJetStepPartitionTriplesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fa.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMapCoeffSpaceOfJetStepPartitionTriples
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMapCoeffSpaceOfJetStepPartitionTriplesStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jetMap_coeffSpace_of_jetStepPartitionTriples : ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (a b : ℕ), a < b → ∀ (lam nu : ι → DomWeight a) (lam' : ι → DomWeight b), (∀ τ, GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.StepWeights (lam τ) (nu τ) (lam' τ)) → JetInVV K lam lam' fun τ => GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry.lastEntry (nu τ) := by sorry
