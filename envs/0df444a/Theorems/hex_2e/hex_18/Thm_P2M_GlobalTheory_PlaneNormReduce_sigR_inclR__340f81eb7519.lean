-- Prove2me | Theorems.hex_2e.hex_18.Thm_P2M_GlobalTheory_PlaneNormReduce_sigR_inclR__340f81eb7519
-- name    : P2M_GlobalTheory_PlaneNormReduce_sigR_inclR__340f81eb7519
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:01.947537+00:00
-- url     : https://prove2.me/theorems/2e181f35-b955-57c1-9d44-35e609a7809d
-- title:
--   P2 M Global Theory Plane Norm Reduce sig R incl R  340f81eb7519: P2 M Global Theory Plane Norm Reduce sig R incl R  340f81eb7519
-- statement:
--   The P2 M Global Theory Plane Norm Reduce sig R incl R  340f81eb7519 construction uses the P2 M Global Theory Plane Norm Reduce sig R incl R  340f81eb7519 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetPlaneReduction.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetPlaneReduction.lean#L15-L17

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_9e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetPlaneReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaneNormReduce
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_PlaneNormReduce_sigR_inclR__340f81eb7519 (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) (e : E) :
    sigR R σ (inclR R e) = inclR R (σ e) := by sorry

alias «GlobalTheory».«PlaneNormReduce».«sigR_inclR'» := P2M_GlobalTheory_PlaneNormReduce_sigR_inclR__340f81eb7519
