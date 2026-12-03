-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.vb_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:33:28.691045+00:00
-- url     : https://prove2.me/submissions/fd7bf55b-81a2-4fc1-b16f-a9e130841711

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_f2.hex_cf.Thm_Formalism_L2_Col_RowPar_bAt_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution (n : ℕ) : ∃ z : ℤ, (of P).vb n = z := by
  unfold RowPar.vb
  split_ifs with h
  · exact P.v_int ⟨n, h⟩
  · obtain ⟨z, hz⟩ := bAt_int P (n - (R.k - 1))
    exact ⟨-z, by rw [hz]; push_cast; ring⟩
end Formalism.L2.Col.RowPar
