-- Prove2me | Theorems.hex_06.hex_a4.Thm_P2M_GlobalTheory_TrEll_trace_star__eq_bbcb2aa222a9
-- name    : P2M_GlobalTheory_TrEll_trace_star__eq_bbcb2aa222a9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:25.603649+00:00
-- url     : https://prove2.me/theorems/06a4930a-1066-5168-b27f-5e816d6d3ca3
-- title:
--   P2 M Global Theory Tr Ell trace star  eq bbcb2aa222a9: P2 M Global Theory Tr Ell trace star  eq bbcb2aa222a9
-- statement:
--   The P2 M Global Theory Tr Ell trace star  eq bbcb2aa222a9 construction uses the P2 M Global Theory Tr Ell trace star  eq bbcb2aa222a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StarStarOfInvol.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StarStarOfInvol.lean#L22-L32

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_bf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StarStarOfInvol
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open GlobalTheory GlobalTheory.TrEll

theorem P2M_GlobalTheory_TrEll_trace_star__eq_bbcb2aa222a9 : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (n : ℕ) (P : PPol σ n) (l : Fld P), Algebra.trace E (Fld P) (star' P l) = σ (Algebra.trace E (Fld P) l) := by sorry

alias «GlobalTheory».«TrEll».«trace_star'_eq» := P2M_GlobalTheory_TrEll_trace_star__eq_bbcb2aa222a9
