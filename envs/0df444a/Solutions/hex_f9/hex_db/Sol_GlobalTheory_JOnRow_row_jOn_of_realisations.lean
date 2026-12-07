-- Prove2me | solution 1 for GlobalTheory.JOnRow.row_jOn_of_realisations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:28:34.89456+00:00
-- url     : https://prove2.me/submissions/e8379e3f-117e-41aa-a8b2-ff048d56c255

import Mathlib
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ClassCountBoundAtConstructedPoints
import Definitions.hex_48.hex_ef.Def_Formalism_LocalToGlobal_IndefiniteReal_TrISepWith
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_V0MapIotaEqTopRealStatement
import Definitions.hex_03.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowJOnOfRealisations
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_73.hex_75.Thm_GlobalTheory_Fc_RowE_imp
import Theorems.hex_77.hex_e2.Thm_GlobalTheory_Fc_Row_imp
import Theorems.hex_cf.hex_5d.Thm_GlobalTheory_Fc_w3_a
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_6a.hex_0c.Thm_GlobalTheory_T_V0_map_iota_eq_top_real
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx NumberField GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.JOnRow
namespace GlobalTheory.JOnRow
theorem _root_.solution : ∀ (Bd : BdT) (Q' : V4.Slot) (Lk : LkT Bd), Row Q' Lk (AtAll fun D O _ _ => ∃ (Rc : RecT O.ex) (P : RowSideFamily O.ex) (Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs)) (Spf : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (Dcf Zs)) (Zscf : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3) (S : Formalism.L2.SG.SpectralTiesReal.STiesR Rc) (Ks : Type) (_ : Field Ks) (_ : NumberField Ks) (_ : Algebra Ks D.what₂.LL) (Q : RealT Rc P Dcf Spf Zscf S Ks) (s : ℕ), P.A3.fam3.Ok3 s ∧ P.A3.fam3.TypesSep3 ∧ PrimRows3 Q.Rl Q.F) → R0.JInvariantConditionAtConstructedPoints Q' Lk := by
  intro Bd Q' Lk h
  refine Row.imp h fun 𝒜 σ _ hA => ?_
  refine ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm _ hc _ => ?_⟩⟩
  refine ⟨Fm.x1 + 1, fun x hx i => ?_⟩
  have hx' : Fm.x1 < x := by linarith
  obtain ⟨Rc, P, Dcf, Spf, Zscf, S, Ks, i1, i2, i3, Q, s, h1, h2, h3⟩ := hA Fm (w3_a hc) x hx' i
  exact GlobalTheory.T.V0_map_iota_eq_top_real _ _ _ _ _ _ _ _ _ Rc P Dcf Spf Zscf S Ks i1 i2 i3 Q s h1 h2 h3
end GlobalTheory.JOnRow
