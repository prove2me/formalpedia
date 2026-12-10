-- Prove2me | Theorems.hex_3d.hex_ff.Thm_Formalism_L2_DIV_DivisionPackageKernel_pin
-- name    : Formalism.L2.DIV.DivisionPackageKernel.pin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:10:42.852984+00:00
-- url     : https://prove2.me/theorems/3dff0249-0b13-5ea0-91b8-ab14e4e40afb
-- title:
--   Division Package Kernel: pin
-- statement:
--   The Division Package Kernel construction uses the pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeSel.lean#L280-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeSel.lean#L280-L286

import Mathlib
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Definitions.hex_f6.hex_f5.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeMkF
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_78.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeSel
import Theorems.hex_7f.hex_29.Thm_Formalism_L2_DIV_EvTie3_pin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.BasicNotions.DV
open Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}

theorem Formalism.L2.DIV.DivisionPackageKernel.pin {R : DivisionRowsKernel ex} {C Cabs : ℝ} (Pt : DivisionPackageKernel R C Cabs) (u : D.what₂.Word) (t : R.P.A3.fam3.base3.Tup)
    (x : Fin (ramDim R.c.W R.c.Ch R.c.hX (R.c.wd (Pt.wU u))) → D.what₂.LL)
    (F : Fin ((R.P.A3.side3 R.P.Ps R.P.ψs Pt.Pk.Zs).nV t) → D.what₂.LL) :
    D.what₂.embLL (colPer R.c.hX (R.c.hP t) R.c.Xg (R.c.ker t (Pt.wU u)) (R.c.hF t (Pt.wU u)) (R.c.hL t) (R.c.ev Pt.Pk.Zs t) x F) =
      D.what₂.perCol u (R.P.I.tup t) (D.jN u (Pt.eNu u x)) (R.P.I.jA t ((rV0 D R.P.A3.A R.P.Ps R.P.ψs t).mulVec F)) := by sorry
