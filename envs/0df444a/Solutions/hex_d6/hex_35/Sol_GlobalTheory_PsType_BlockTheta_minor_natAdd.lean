-- Prove2me | solution 1 for GlobalTheory.PsType.BlockTheta.minor_natAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:07:16.269184+00:00
-- url     : https://prove2.me/submissions/778e2811-d169-4477-bbbc-e0efe034d034

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
import Theorems.hex_e9.hex_c6.Thm_GlobalTheory_PsType_BlockTheta_emb_ll
import Theorems.hex_af.hex_f5.Thm_GlobalTheory_PsType_BlockTheta_emb_lr
import Theorems.hex_b2.hex_02.Thm_GlobalTheory_PsType_BlockTheta_emb_rl
import Theorems.hex_ca.hex_3e.Thm_GlobalTheory_PsType_BlockTheta_emb_rr
import Theorems.hex_22.hex_06.Thm_GlobalTheory_PsType_BlockTheta_eqvR_inl
import Theorems.hex_9d.hex_66.Thm_GlobalTheory_PsType_BlockTheta_eqvR_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.BlockTheta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace GlobalTheory.PsType.BlockTheta
theorem _root_.solution (a : GL (Fin r) k) (b : GL (Fin t) k) (j : Fin t) :
    minor (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)) (Fin.natAdd r j) = a.val.det * minor b j := by
  unfold minor
  rw [← Matrix.det_submatrix_equiv_self (eqvR j)]
  rw [show ((emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)).val.toSquareBlockProp fun x => x ≤ Fin.natAdd r j).submatrix (eqvR j) (eqvR j)
      = fromBlocks a.val 0 0 (b.val.toSquareBlockProp fun x => x ≤ j) by
    ext (y | y) (z | z) <;> simp only [toSquareBlockProp, toBlock, submatrix_apply, eqvR_inl, eqvR_inr,
      emb_ll, emb_lr, emb_rl, emb_rr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]]
  rw [det_fromBlocks_zero₂₁]
end GlobalTheory.PsType.BlockTheta
