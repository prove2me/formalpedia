-- Prove2me | solution 1 for Formalism.L2.Col.colUSym_eq_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:47:45.82105+00:00
-- url     : https://prove2.me/submissions/40964025-c154-46fb-9b6d-9638d5b3e8f5

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Theorems.hex_05.hex_b0.Thm_Formalism_L2_Col_colLevSym_pred
import Theorems.hex_a0.hex_fe.Thm_Formalism_L2_Col_N_pred_eq
import Theorems.hex_79.hex_3b.Thm_Formalism_L2_Col_levU_parFam_eq_lev_inf
import Theorems.hex_46.hex_2c.Thm_Formalism_L2_Col_t_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (hc : Formalism.BasicNotions.CMData X.F X.E) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) {j : ℕ} (hj : j + 1 = R.m) :
    colUSym hc Ch u j = Formalism.L2.DIV.lev hc 1 1
        (parDat (r_le_N_of_le hj.ge) R.t j (rPsymF Ch) (fun w => extChi fun s => Ch.chi s w)) ⊓
      ⨅ Q ∈ Pr.vT u, mirAt (F := X.F) (R.N j) Q := by
  unfold colUSym
  rw [colLevSym_pred Ch hj]
  exact levU_parFam_eq_lev_inf hc (r_le_N_of_le hj.ge) (t_pos R) (N_pred_eq hj) _ _ _
end Formalism.L2.Col
