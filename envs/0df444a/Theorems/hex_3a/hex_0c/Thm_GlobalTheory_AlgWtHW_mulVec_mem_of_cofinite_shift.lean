-- Prove2me | Theorems.hex_3a.hex_0c.Thm_GlobalTheory_AlgWtHW_mulVec_mem_of_cofinite_shift
-- name    : GlobalTheory.AlgWtHW.mulVec_mem_of_cofinite_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:47.366311+00:00
-- url     : https://prove2.me/theorems/3a0c4dbe-8169-49ac-b255-f515f335d179
-- title:
--   Alg Wt HW: mul Vec mem of cofinite shift
-- statement:
--   The Alg Wt HW construction uses the mul Vec mem of cofinite shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolyRepMulVecMemOfCofiniteScalarShift.lean#L7-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolyRepMulVecMemOfCofiniteScalarShift.lean#L7-L72

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_fe.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyRepMulVecMemOfCofiniteScalarShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW

theorem GlobalTheory.AlgWtHW.mulVec_mem_of_cofinite_shift : ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (S : Submodule ℂ (ι → ℂ)) (v : ι → ℂ)
    (B : GL (Fin n) ℂ) (F : Set ℂ), F.Finite →
    (∀ s ∉ F, ∀ C : GL (Fin n) ℂ, C.val = B.val + s • (1 : Matrix (Fin n) (Fin n) ℂ) → Φ C *ᵥ v ∈ S) →
    Φ B *ᵥ v ∈ S := by sorry
