-- Prove2me | solution 1 for Formalism.L2.Col.sl_insEquiv_of_val_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:58:10.022564+00:00
-- url     : https://prove2.me/submissions/e24c4f36-4b8a-4a25-aa74-44080505af3a

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ] {N c k N' : ℕ} (hk : k ≤ N) (hN' : N' = N + c)
namespace Formalism.L2.Col
theorem _root_.solution (q : Fin c) (a : Fin N') (h : a.val = k + q.val) :
    insEquiv N c k N' hk hN' a = Sum.inr q := by
  have : a = (insEquiv N c k N' hk hN').symm (Sum.inr q) := Fin.ext h
  rw [this, Equiv.apply_symm_apply]
end Formalism.L2.Col
