-- Prove2me | Theorems.hex_3f.hex_9c.Thm_GlobalTheory_TrFormNd_eq_zero_of_trace_mul_eq_zero
-- name    : GlobalTheory.TrFormNd.eq_zero_of_trace_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:25:11.062622+00:00
-- url     : https://prove2.me/theorems/3f9c754b-8dbe-42d1-a9ff-44e84bc8ef45
-- title:
--   Tr Form Nd: eq zero of trace mul eq zero
-- statement:
--   The Tr Form Nd construction uses the eq zero of trace mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfTraceMulEqZeroSemisimpleRep.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfTraceMulEqZeroSemisimpleRep.lean#L12-L25

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_a9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfContinuousTrace
import Definitions.hex_a6.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_SemisimpleOfTraceFormNondegenerate
import Definitions.hex_2a.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilpotentAscent
import Definitions.hex_cb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTraceMulEqZeroSemisimpleRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
open GlobalTheory GlobalTheory.TrFormNd

theorem GlobalTheory.TrFormNd.eq_zero_of_trace_mul_eq_zero : ∀ (k Γ : Type) [Field k] [CharZero k] [Group Γ] (a : ℕ) (r : Γ →* GL (Fin a) k), IsSSRep r → ∀ M ∈ Submodule.span k (Set.range fun g => ((r g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k)), (∀ g, (M * ((r g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k)).trace = 0) → M = 0 := by sorry
