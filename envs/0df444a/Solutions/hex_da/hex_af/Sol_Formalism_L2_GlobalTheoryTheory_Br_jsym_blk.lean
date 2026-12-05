-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.jsym_blk
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:51.066944+00:00
-- url     : https://prove2.me/submissions/83edd5d1-b8c2-452a-addf-5f8cbe128e5b

import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabFunGen
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
import Theorems.hex_8a.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_Br_blkDg_mul
import Theorems.hex_89.hex_c3.Thm_Formalism_L2_GlobalTheoryTheory_Br_blkDg_one
import Theorems.hex_1e.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_Br_injsym_blk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {K : Type} {n : ℕ}
theorem solution [Field K] {N k rS t : ℕ} (hN : n + 1 = N) (hr : rSym k rS ≤ n) (Mp : GL (Fin n) K)
    (hMp : Mp ∈ JSymG K n k rS t false) : ∃ Mm ∈ JSymG K N k rS t true, Mm.1 = blkDg hN Mp.1 := by
  refine ⟨⟨blkDg hN Mp.1, blkDg hN (Mp⁻¹ : GL (Fin n) K).1, ?_, ?_⟩, ⟨injsym_blk hN hr _ hMp.1, injsym_blk hN hr _ hMp.2⟩, rfl⟩
  · rw [← blkDg_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, blkDg_one]
  · rw [← blkDg_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, blkDg_one]
