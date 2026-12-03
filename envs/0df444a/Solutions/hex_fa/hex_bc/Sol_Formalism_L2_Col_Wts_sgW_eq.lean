-- Prove2me | solution 1 for Formalism.L2.Col.Wts.sgW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:04:33.59467+00:00
-- url     : https://prove2.me/submissions/241ef0dc-f797-461a-9a0f-831702ecf9eb

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_bf.hex_9d.Thm_Formalism_L2_Col_RowPar_sg_eq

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
open Formalism.L2.Col.Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
variable {W}
namespace Formalism.L2.Col.Wts
theorem _root_.solution (hW : W.Ok) (τ : X.Tau) (i : Fin (R.N R.m - 1)) :
    ((W.sgW τ).w i : ℚ) = (W.row τ).sgHC i.1 - rhoVec (R.N R.m - 1) i := by
  obtain ⟨P, hP⟩ := hW.row_ok τ
  unfold Wts.sgW
  rw [← hP]
  exact RowPar.sg_eq P i
end Formalism.L2.Col.Wts
