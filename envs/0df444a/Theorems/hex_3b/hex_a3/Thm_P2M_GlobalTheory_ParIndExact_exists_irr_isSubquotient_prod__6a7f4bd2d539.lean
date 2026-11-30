-- Prove2me | Theorems.hex_3b.hex_a3.Thm_P2M_GlobalTheory_ParIndExact_exists_irr_isSubquotient_prod__6a7f4bd2d539
-- name    : P2M_GlobalTheory_ParIndExact_exists_irr_isSubquotient_prod__6a7f4bd2d539
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:31:21.294971+00:00
-- url     : https://prove2.me/theorems/3ba35235-5cfa-5391-8f6f-3d484c3eb9af
-- title:
--   P2 M Global Theory Par Ind Exact exists irr is Subquotient prod  6a7f4bd2d539: P2 M Global Theory Par Ind Exact exists irr is Subquotient prod  6a7f4bd2d539
-- statement:
--   The P2 M Global Theory Par Ind Exact exists irr is Subquotient prod  6a7f4bd2d539 construction uses the P2 M Global Theory Par Ind Exact exists irr is Subquotient prod  6a7f4bd2d539 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L402-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L402-L409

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
open GlobalTheory.ParIndExact

theorem P2M_GlobalTheory_ParIndExact_exists_irr_isSubquotient_prod__6a7f4bd2d539 :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (U : Type) [AddCommGroup U] [Module ℂ U] (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin (r + t)) k) U) (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W), π.IsIrreducible → IsSmooth A → IsSmooth B → HasFiniteLength A → HasFiniteLength B → IsSubquotient π (prod₂ A B) → ∃ (σ₁ : Irr k r) (σ₂ : Irr k t), IsSubquotient σ₁.π A ∧ IsSubquotient σ₂.π B ∧ IsSubquotient π (prod₂ σ₁.π σ₂.π) := by sorry

alias «GlobalTheory».«ParIndExact».«exists_irr_isSubquotient_prod₂» := P2M_GlobalTheory_ParIndExact_exists_irr_isSubquotient_prod__6a7f4bd2d539
