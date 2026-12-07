-- Prove2me | Theorems.hex_28.hex_b4.Thm_GlobalTheory_PsType_subquotient_prinSeries_of_hasVec
-- name    : GlobalTheory.PsType.subquotient_prinSeries_of_hasVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:28:20.55975+00:00
-- url     : https://prove2.me/theorems/28b40eaf-240d-5e7a-bcec-b5daa8892bec
-- title:
--   Ps Type: subquotient prin Series of has Vec
-- statement:
--   The Ps Type construction uses the subquotient prin Series of has Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubquotientPrinSeriesOfHasVec.lean#L19-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubquotientPrinSeriesOfHasVec.lean#L19-L48

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_11.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTorusEigenformOfCompactTorusEigenvectorStatement
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_6c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfMemTwistedJacquetKernelUpperUnitriangulaStatement
import Definitions.hex_95.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterTriangularStatement
import Definitions.hex_2e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePrStatement
import Definitions.hex_43.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubquotientPrinSeriesOfHasVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
noncomputable section
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.subquotient_prinSeries_of_hasVec : GlobalTheory.Published.BernsteinZelevinskyFiniteness → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → π.IsIrreducible → (∀ i, IsSmoothChar (ψ i)) → Ordered ψ → HasVec ψ π → ∃ ω : Fin n → kˣ →* ℂˣ, (∀ i, IsSmoothChar (ω i)) ∧ Agree ψ ω ∧ IsSubquotient π (prinSeries ω) := by sorry
