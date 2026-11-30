-- Prove2me | Theorems.hex_01.hex_00.Thm_GlobalTheory_Mem_DivModel_exists_frame
-- name    : GlobalTheory.Mem.DivModel.exists_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:46.316297+00:00
-- url     : https://prove2.me/theorems/01002cd2-6bac-51e3-bd7b-0013e668f76c
-- title:
--   Div Model: exists frame
-- statement:
--   The Div Model construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L116-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L116-L139

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.Mem.DivModel.exists_frame {n : ℕ} (v : InfinitePlace K) (b : Module.Basis (Fin n) K V) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : V →ₛₗ[v.embedding] E)
    (h : LinearIndependent ℂ (fun a => e (b a))) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, IsUnit X.det ∧
      ∀ x, Formalism.HermitianLatticesTheory.cnorm (Matrix.mulVec X⁻¹ (Formalism.HermitianLatticesTheory.vecAt b v x)) = ‖e x‖ := by sorry
