-- Prove2me | solution 1 for GlobalTheory.LocMatrix.locOrder_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:59:22.997142+00:00
-- url     : https://prove2.me/submissions/edf0605c-be7d-4a60-be0e-6677c2e312d8

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_7a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionAvoidPrime
import Definitions.hex_08.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenOrderFinite
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderContainingIntegers
import Definitions.hex_be.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicFreeAlmostAllStatement
import Definitions.hex_7b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicIsAzumayaAlmostAllStatement
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaFreeRankSqEquivMatrixOverLocalStatement
import Definitions.hex_5c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaMatrixOfFinitePadicAlgebraOfLocalStatement
import Definitions.hex_7f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAll
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_one_tmul_mem_locOrder_of_nsmul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory GlobalTheory.LocMatrix
namespace GlobalTheory.LocMatrix
theorem _root_.solution {B : Type} [Ring B] [Algebra ℚ B] (OB Λ : Subring B) (hle : OB ≤ Λ)
    (N : ℕ) (hN : 0 < N) (hNΛ : ∀ x ∈ Λ, (N : B) * x ∈ OB) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N) :
    locOrder ℓ OB = locOrder ℓ Λ := by
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.image_mono hle)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact GlobalTheory.one_tmul_mem_locOrder_of_nsmul_mem OB x N hN (hNΛ x hx) ℓ hℓ
end GlobalTheory.LocMatrix
