-- Prove2me | solution 1 for GlobalTheory.PsType.BlockTheta.first_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:00.550253+00:00
-- url     : https://prove2.me/submissions/41e9c2d9-e700-476a-bb4f-1a2c40a1ad1c

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
import Theorems.hex_05.hex_94.Thm_GlobalTheory_PsType_BlockTheta_ev_mul_char
import Theorems.hex_e1.hex_aa.Thm_GlobalTheory_PsType_BlockTheta_ev_at_one
import Theorems.hex_38.hex_12.Thm_GlobalTheory_PsType_BlockTheta_minor_last
import Theorems.hex_c2.hex_52.Thm_GlobalTheory_PsType_BlockTheta_nxt_castAdd_castSucc
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_PsType_BlockTheta_nxt_castAdd_last
import Theorems.hex_5c.hex_fc.Thm_GlobalTheory_PsType_BlockTheta_nxt_last_one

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
theorem _root_.solution : ∀ (r t : ℕ) (ψ : Fin (r + t) → kˣ →* ℂˣ) (a : GL (Fin r) k),
    (∏ i : Fin r, ev (ψ (Fin.castAdd t i) / nxt ψ (Fin.castAdd t i)) (minor a i)) *
      ev (head fun j : Fin t => ψ (Fin.natAdd r j)) a.val.det = theta (fun i => ψ (Fin.castAdd t i)) a
  | 0, t, ψ, a => by simp [theta, Matrix.det_isEmpty, ev_at_one]
  | r + 1, t, ψ, a => by
    unfold theta
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc, minor_last, nxt_castAdd_last,
      nxt_last_one, ← ev_mul_char, div_mul_cancel, div_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [nxt_castAdd_castSucc]
end GlobalTheory.PsType.BlockTheta
