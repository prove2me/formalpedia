-- Prove2me | Theorems.hex_10.hex_ae.Thm_P2M_GlobalTheory_LeftEndJacquet_exists_injective_ind__82fb0998f117
-- name    : P2M_GlobalTheory_LeftEndJacquet_exists_injective_ind__82fb0998f117
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:40.294211+00:00
-- url     : https://prove2.me/theorems/10ae09b4-b548-556e-beb3-2ac55f76bc9f
-- title:
--   P2 M Global Theory Left End Jacquet exists injective ind  82fb0998f117: P2 M Global Theory Left End Jacquet exists injective ind  82fb0998f117
-- statement:
--   The P2 M Global Theory Left End Jacquet exists injective ind  82fb0998f117 construction uses the P2 M Global Theory Left End Jacquet exists injective ind  82fb0998f117 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L152-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L152-L173

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_14.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolateStatement
import Definitions.hex_ac.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacterStatement
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeftEndJacquet

theorem P2M_GlobalTheory_LeftEndJacquet_exists_injective_ind__82fb0998f117 : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n a b : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ⊕ b ≃ n) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GL n k) V) (σ : Representation ℂ (GL a k × GL b k) W), IsSmooth π → π.IsIrreducible →
    ∀ (p : (jac₂ e π).IntertwiningMap σ), (∃ v, p v ≠ 0) →
    ∃ φ : π.IntertwiningMap (ind₂ e σ), Function.Injective φ := by sorry

alias «GlobalTheory».«LeftEndJacquet».«exists_injective_ind₂» := P2M_GlobalTheory_LeftEndJacquet_exists_injective_ind__82fb0998f117
