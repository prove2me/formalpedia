-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.Model.ga_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:09:57.317082+00:00
-- url     : https://prove2.me/submissions/d7a4dd59-db47-4dfc-a6d4-4677025a7cc6

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_cd.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotLeafMMZero
import Theorems.hex_f6.hex_8a.Thm_GlobalTheory_BigTop_Fun_Model_N_eq
import Theorems.hex_0b.hex_dc.Thm_GlobalTheory_BigTop_Fun_Model_nr_eq
import Theorems.hex_ef.hex_0d.Thm_GlobalTheory_BigTop_Fun_Model_s_eq
import Theorems.hex_e8.hex_eb.Thm_GlobalTheory_BigTop_Fun_Model_Lc_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_18.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_s_eq
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_8d.hex_35.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_s_eq
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_ca.hex_dd.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_LocV_s_eq
import Theorems.hex_31.hex_86.Thm_Formalism_MainNotions_Lnk_Mod_s_eq
import Theorems.hex_0f.hex_2e.Thm_GlobalTheory_BesselCompare_N_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
variable {p : PtAt ex Csz} {CF : ℝ} (d : FunIn p CF)
namespace GlobalTheory.BigTop.Fun.Model
theorem _root_.solution (C : ℝ) : d.O.ga C = GlobalTheory.ChiGrid.gap D C := by
  unfold FunData.ga GlobalTheory.ChiGrid.gap
  rw [N_eq, nr_eq, s_eq, Lc_eq d]; rfl
end GlobalTheory.BigTop.Fun.Model
