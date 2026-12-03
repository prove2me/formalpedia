-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.lamV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:49:08.125867+00:00
-- url     : https://prove2.me/submissions/e47d106b-56af-4abe-be49-76176082afe5

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_52.hex_54.Thm_Formalism_L2_Col_ofQ_w
import Theorems.hex_f1.hex_c7.Thm_Formalism_L2_Col_RowPar_lamVQ_anti
import Theorems.hex_6f.hex_30.Thm_Formalism_L2_Col_RowPar_lamVQ_int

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
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) (i : Fin R.nV) :
    ((((of P).lamV j).w i : ℤ) : ℚ) = (of P).lamVQ j i := by
  exact ofQ_w (lamVQ_anti P h1 h2) (lamVQ_int P h1 h2) i
end Formalism.L2.Col.RowPar
