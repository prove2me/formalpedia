-- Prove2me | Theorems.hex_09.hex_62.Thm_GlobalTheory_FinGL_LeviWh_leviWh_eq_one
-- name    : GlobalTheory.FinGL.LeviWh.leviWh_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:02:53.893846+00:00
-- url     : https://prove2.me/theorems/0962c35f-faff-5ca5-a6b4-d9a1eb338426
-- title:
--   Levi Wh: levi Wh eq one
-- statement:
--   The Levi Wh construction uses the levi Wh eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviWhittakerEqOneOfCuspidal.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviWhittakerEqOneOfCuspidal.lean#L40-L49

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColumnCharacterEigenSubmoduleNeBotStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePredStatement
import Definitions.hex_61.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOneStatement
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCommonFixedLeOneOfCommutingHeckeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOneStatement
import Definitions.hex_66.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeOne
import Definitions.hex_77.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerEqOneOfCuspidal
import Theorems.hex_a9.hex_4c.Thm_GlobalTheory_BlockDecompositionExistence_leviWh_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {b : Fin r → ℕ}

theorem GlobalTheory.FinGL.LeviWh.leviWh_eq_one : ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (r : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Fin r → ℕ)
    (σ : Representation ℂ (blockTri (κ := F) b) V), IsCuspDatum b σ → leviWh ψ b σ = 1 := by sorry
