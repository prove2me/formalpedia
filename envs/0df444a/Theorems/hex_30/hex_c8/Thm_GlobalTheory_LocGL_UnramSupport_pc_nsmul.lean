-- Prove2me | Theorems.hex_30.hex_c8.Thm_GlobalTheory_LocGL_UnramSupport_pc_nsmul
-- name    : GlobalTheory.LocGL.UnramSupport.pc_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:25:35.50641+00:00
-- url     : https://prove2.me/theorems/30c8988a-5114-5225-993d-2d0e95292d53
-- title:
--   Unram Support: pc nsmul
-- statement:
--   The Unram Support construction uses the pc nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialOfCountZero.lean#L174-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialOfCountZero.lean#L174-L177

import Mathlib
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_cc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClasses
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnramSupport
open MvPolynomial ValuativeRel GlobalTheory.LocGL.SupportRing GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult GlobalTheory.SmGL.Segment
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.UnramSupport.pc_nsmul {Ψ : GrothGL k ≃+ MvPolynomial (Segment k) ℤ} (t : Multiset (IrrGL k)) (a : ℕ) :
    pc Ψ (a • t) = pc Ψ t ^ a := by sorry
