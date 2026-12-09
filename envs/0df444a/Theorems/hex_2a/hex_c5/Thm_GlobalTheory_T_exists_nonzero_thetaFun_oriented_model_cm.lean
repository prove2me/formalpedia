-- Prove2me | Theorems.hex_2a.hex_c5.Thm_GlobalTheory_T_exists_nonzero_thetaFun_oriented_model_cm
-- name    : GlobalTheory.T.exists_nonzero_thetaFun_oriented_model_cm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:55:07.707463+00:00
-- url     : https://prove2.me/theorems/2ac55a7c-c8ef-590a-9ca2-2da01ed52fd4
-- title:
--   T: exists nonzero theta Fun oriented model cm
-- statement:
--   The T construction uses the exists nonzero theta Fun oriented model cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroThetaFunOrientedModelCmStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroThetaFunOrientedModelCmStatement.lean#L10-L14

import Mathlib
import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_6a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaFunOrientedModelCm
import Definitions.hex_30.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaFunOrientedModelCmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels

theorem GlobalTheory.T.exists_nonzero_thetaFun_oriented_model_cm : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ →
      ∃ f₀ : Formalism.IndefR.DatumF.WOF F E nS nT → ℂ, Formalism.IndefR.DatumF.IsThetaFunOF σ JS JT ξ₀ B.ψ f₀ ∧ f₀ ≠ 0 := by sorry
