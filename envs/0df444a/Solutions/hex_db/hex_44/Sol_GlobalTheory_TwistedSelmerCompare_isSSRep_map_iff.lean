-- Prove2me | solution 1 for GlobalTheory.TwistedSelmerCompare.isSSRep_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:30.051178+00:00
-- url     : https://prove2.me/submissions/089bba82-dd4a-4d0b-a00a-e7489e73508c

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_c6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepTraceNondegenerateStatement
import Definitions.hex_34.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerateStatement
import Definitions.hex_4a.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormSpanRepNondegenerateMapRepIffStatement
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicAutomorphismUnique
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompareIntegral
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Definitions.hex_48.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SameCharacterCommonExtension
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalHomOfNatCast
import Theorems.hex_c3.hex_75.Thm_GlobalTheory_T_eq_zero_of_trace_mul_eq_zero_of_isSSRep
import Theorems.hex_16.hex_dc.Thm_GlobalTheory_T_traceForm_nondegenerate_span_mapRep_iff
import Theorems.hex_d5.hex_8d.Thm_P2M_GlobalTheory_T_isSSRep_of_trace_nondegenerate__c82afa341741


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open GlobalTheory GlobalTheory.TwistedSelmerCompare
namespace GlobalTheory.TwistedSelmerCompare
theorem _root_.solution {Γ K L : Type} [Group Γ] [Field K] [Field L] [CharZero K] [CharZero L] (f : K →+* L)
    {a : ℕ} (ρ : Γ →* GL (Fin a) K) : IsSSRep (mapRep f ρ) ↔ IsSSRep ρ :=
  ⟨fun h => GlobalTheory.T.isSSRep_of_trace_nondegenerate' Γ K a ρ ((GlobalTheory.T.traceForm_nondegenerate_span_mapRep_iff Γ K L f a ρ).1 (GlobalTheory.T.eq_zero_of_trace_mul_eq_zero_of_isSSRep Γ L a _ h)),
    fun h => GlobalTheory.T.isSSRep_of_trace_nondegenerate' Γ L a _ ((GlobalTheory.T.traceForm_nondegenerate_span_mapRep_iff Γ K L f a ρ).2 (GlobalTheory.T.eq_zero_of_trace_mul_eq_zero_of_isSSRep Γ K a ρ h))⟩
end GlobalTheory.TwistedSelmerCompare
