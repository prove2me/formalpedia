-- Prove2me | Theorems.hex_04.hex_d5.Thm_Formalism_L2_RowDataTransport_dcPt_move
-- name    : Formalism.L2.RowDataTransport.dcPt_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T08:18:36.073857+00:00
-- url     : https://prove2.me/theorems/04d59c92-395f-5624-94a4-6c9af0c08df0
-- title:
--   Row Data Transport: dc Pt move
-- statement:
--   The Row Data Transport construction uses the dc Pt move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PtKOfReal.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PtKOfReal.lean#L28-L41

import Definitions.hex_78.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeSel
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_48.hex_ef.Def_Formalism_LocalToGlobal_IndefiniteReal_TrISepWith
import Definitions.hex_c6.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTP
import Definitions.hex_9f.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_BrTied3Hold
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_4a.hex_0c.Def_Formalism_LocalToGlobal_PtKOfReal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism Formalism.L2 Formalism.L2.RowDataTransport
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}

theorem Formalism.L2.RowDataTransport.dcPt_move {P : RowSideFamily ex} (hDc : RowsHoldDcPt3 P) {Z : DefSub P.A3.fam3.amb3} (hZ : Z = P.Zs)
    {S0' : IndefData (P.A3.side3 P.P0 P.ψ0 Z)} {S1' : IndefData (P.A3.side3 P.Ps P.ψs Z)} {Dc' : DefCols (P.A3.side3 P.Ps P.ψs Z)}
    (hD : HEq Dc' P.Dc) (hS0 : HEq S0' P.S0) (hS1 : HEq S1' P.S1)
    {I' : DivisionCompatibilityDataThreeSided D P.A3 P.P0 P.ψ0 P.Ps P.ψs Z S0' S1' ex.p0 Dc'} (hI : HEq I' P.I) :
    ∀ (u : D.what₂.Word) (t : P.A3.fam3.base3.Tup) (x : Fin (Dc'.a (I'.wU u)) → D.what₂.LL)
      (F : Fin ((P.A3.side3 P.Ps P.ψs Z).nV t) → D.what₂.LL),
      D.what₂.embLL (Dc'.Pt (I'.wU u) t x F) =
        D.what₂.perCol u (I'.tup t) (D.jN u (I'.eNu u x)) (I'.jA t ((rV0 D P.A3.A P.Ps P.ψs t).mulVec F)) := by sorry
