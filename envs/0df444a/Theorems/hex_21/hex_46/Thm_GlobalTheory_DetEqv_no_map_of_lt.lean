-- Prove2me | Theorems.hex_21.hex_46.Thm_GlobalTheory_DetEqv_no_map_of_lt
-- name    : GlobalTheory.DetEqv.no_map_of_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:26:08.902667+00:00
-- url     : https://prove2.me/theorems/214678b4-33f2-5b63-a153-9bad5e2dc10a
-- title:
--   Det Eqv: no map of lt
-- statement:
--   The Det Eqv construction uses the no map of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeInvLeviEmb.lean#L69-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeInvLeviEmb.lean#L69-L172

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_dd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantVanishingAtZeroStatement
import Definitions.hex_3e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanishStatement
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInductionStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUniqueStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlockStatement
import Definitions.hex_8c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeInvLeviEmb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.DetEqv

theorem GlobalTheory.DetEqv.no_map_of_lt : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x x' n : ℕ), n < x' → ∀ (α β : kˣ →* ℂˣ), GlobalTheory.SmGL.IsSmoothChar α → GlobalTheory.SmGL.IsSmoothChar β → (∀ t : ℝ, α * β⁻¹ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) →
    ∀ T : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin (x + x')) k) →ₗ[ℂ]
        GlobalTheory.SmGL.IndSp (GlobalTheory.ThK.MidJac.e2 x x') (GlobalTheory.SmGL.ofChar (GlobalTheory.ThK.DetProd.twoDet x x' α β)),
      (∀ (h : GL (Fin (x + x')) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin (x + x')) k)),
        (∀ X, (Φ' : Matrix (Fin n) (Fin (x + x')) k → ℂ) X = (α (Matrix.GeneralLinearGroup.det h) : ℂ) *
          ((GlobalTheory.SplitWeil.nabs k (Matrix.GeneralLinearGroup.det h) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (Φ : Matrix (Fin n) (Fin (x + x')) k → ℂ) (X * Matrix.transpose ((h⁻¹ : GL (Fin (x + x')) k) : Matrix (Fin (x + x')) (Fin (x + x')) k))) →
        T Φ' = GlobalTheory.ThK.MidJac.detInd x x' α β h (T Φ)) →
      T = 0 := by sorry
