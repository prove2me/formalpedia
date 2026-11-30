-- Prove2me | Theorems.hex_21.hex_f1.Thm_P2M_GlobalTheory_ParIndExact_ind__of_injective_88dde2c9757b
-- name    : P2M_GlobalTheory_ParIndExact_ind__of_injective_88dde2c9757b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:45.64346+00:00
-- url     : https://prove2.me/theorems/21f1d4f0-9146-554c-9b35-0fca42c05ab3
-- title:
--   P2 M Global Theory Par Ind Exact ind  of injective 88dde2c9757b: P2 M Global Theory Par Ind Exact ind  of injective 88dde2c9757b
-- statement:
--   The P2 M Global Theory Par Ind Exact ind  of injective 88dde2c9757b construction uses the P2 M Global Theory Par Ind Exact ind  of injective 88dde2c9757b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L270-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L270-L276

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : Type} [Fintype n] [DecidableEq n] {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem P2M_GlobalTheory_ParIndExact_ind__of_injective_88dde2c9757b (e : a ⊕ b ≃ n) {V₁ V U : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {ρ₁ : Representation ℂ (GL a k × GL b k) V₁} {ρ : Representation ℂ (GL a k × GL b k) V}
    (ι : ρ₁.IntertwiningMap ρ) (hι : Function.Injective ι) {π : Representation ℂ (GL n k) U}
    (h : IsSubquotient π (ind₂ e ρ₁)) : IsSubquotient π (ind₂ e ρ) := by sorry

alias «GlobalTheory».«ParIndExact».«ind₂_of_injective» := P2M_GlobalTheory_ParIndExact_ind__of_injective_88dde2c9757b
