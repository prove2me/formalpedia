-- Prove2me | solution 1 for Formalism.L2.Col.adjacency_level_zero_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T11:48:50.111699+00:00
-- url     : https://prove2.me/submissions/99743c0a-095f-49a4-b41d-703e6fb073a2

import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_ab.hex_80.Def_Formalism_LocalToGlobal_Columns_TiedMvC
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_57.hex_52.Thm_Formalism_L2_Col_hxG_toGLb0
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec} {u : D.what₂.Word} {A : CF.AtTTied u} {P : ∀ i hi, CF.LvTied u A i hi} (H : CH.HermCols D) (M : AtTMovesC A P)
namespace Formalism.L2.Col
theorem _root_.solution (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0) (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c))
    (h : Formalism.L2.Herm.AdStep D.sp.cm.sig D.sp.gram0 (H.lev0 u).U ((H.lev0 u).y c) ((H.lev0 u).y ((D.fm u).dn 0 v c g))
      (Formalism.L2.Forms.reGL (Formalism.L2.Forms.rank_eq_first_level D.R).symm _ (M.dnG 0 (Nat.zero_le _) v c g).1) (H.vT u v).1) :
    CH.Ad0 D H u c ((D.fm u).dn 0 v c g) (M.toMoves.dnG 0 v c g) v := by
  show Formalism.L2.Herm.AdStep _ _ _ _ _ (Formalism.L2.Herm.toGLb ((D.sp.X 0).frame.reindex (finCongr D.sp.rank0)) (M.dnS 0 v c g).1) _
  rw [M.dnS_eq 0 (Nat.zero_le _), hxG_toGLb0]
  exact h
end Formalism.L2.Col
