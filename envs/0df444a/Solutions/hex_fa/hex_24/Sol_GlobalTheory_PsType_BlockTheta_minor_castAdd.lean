-- Prove2me | solution 1 for GlobalTheory.PsType.BlockTheta.minor_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:49:45.782806+00:00
-- url     : https://prove2.me/submissions/0533efd7-95e3-4be9-a908-9302081a8d06

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
import Theorems.hex_e9.hex_c6.Thm_GlobalTheory_PsType_BlockTheta_emb_ll
import Theorems.hex_b2.hex_d8.Thm_GlobalTheory_PsType_BlockTheta_eqvL_val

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
theorem _root_.solution (a : GL (Fin r) k) (b : GL (Fin t) k) (i : Fin r) :
    minor (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)) (Fin.castAdd t i) = minor a i := by
  unfold minor
  rw [← Matrix.det_submatrix_equiv_self (eqvL i)]
  congr 1
  ext y z
  simp only [toSquareBlockProp, toBlock, submatrix_apply, eqvL_val, emb_ll]
end GlobalTheory.PsType.BlockTheta
