-- Prove2me | Theorems.hex_3d.hex_1a.Thm_GlobalTheory_TraceConjugacy_exists_conj_of_trace_eq_local
-- name    : GlobalTheory.TraceConjugacy.exists_conj_of_trace_eq_local
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:05:31.754399+00:00
-- url     : https://prove2.me/theorems/3d1a89d0-e11e-54fa-93ab-b864e8fc5a91
-- title:
--   Trace Conjugacy: exists conj of trace eq local
-- statement:
--   The Trace Conjugacy construction uses the exists conj of trace eq local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjOfTraceEqResiduallyAbsIrreducibleDVR.lean#L93-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjOfTraceEqResiduallyAbsIrreducibleDVR.lean#L93-L133

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_5f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfSpanResidueEqTop
import Definitions.hex_78.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjOfTraceEqResiduallyAbsIrreducibleDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TraceConjugacy
open Matrix

theorem GlobalTheory.TraceConjugacy.exists_conj_of_trace_eq_local {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ]
    {a : ℕ} (ρ ρ' : Γ →* GL (Fin a) O)
    (h : Formalism.MainNotions.N.AbsIrrSub (Formalism.MainNotions.N.mapRep (IsLocalRing.residue O) ρ) ⊤)
    (htr : ∀ g, ((ρ g : GL (Fin a) O) : Matrix (Fin a) (Fin a) O).trace =
      ((ρ' g : GL (Fin a) O) : Matrix (Fin a) (Fin a) O).trace) :
    ∃ U : GL (Fin a) O, ∀ g, ρ' g * U = U * ρ g := by sorry
