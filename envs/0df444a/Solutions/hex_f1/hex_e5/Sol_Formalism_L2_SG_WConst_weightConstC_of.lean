-- Prove2me | solution 1 for Formalism.L2.SG.WConst.weightConstC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:16:52.611872+00:00
-- url     : https://prove2.me/submissions/18751526-e821-459a-85f7-4a6f08b6dee2

import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_ff.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstB
import Theorems.hex_53.hex_6e.Thm_Formalism_L2_SG_WConst_nW_eq
import Theorems.hex_75.hex_13.Thm_Formalism_L2_SG_WConst_isPtL_of_ptOfList
import Theorems.hex_3c.hex_bd.Thm_Formalism_L2_SG_WConst_ne_zero_of_totPos
import Theorems.hex_49.hex_0b.Thm_Formalism_HC_Frame_n0_pos
import Theorems.hex_df.hex_f1.Thm_Formalism_L2_SG_DataInst_phi_pos
import Theorems.hex_aa.hex_79.Thm_Formalism_L2_SG_Pf_n0_pos
import Theorems.hex_5a.hex_97.Thm_Formalism_L2_SG_WConst_Gv_ptC
import Theorems.hex_d8.hex_53.Thm_Formalism_L2_SG_WConst_Gv_zhatO
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.WConst
theorem _root_.solution {sc : ℝ} {i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k} (c : ℝ)
    (hPR : PtRepExists X u u' sc i0 i0') (hE : EligTotPos X Y u u') :
    Formalism.L2.SG.Pf.RowForm.WeightConstC X Y u u' c := by
  intro hc p w hp ht
  obtain ⟨t, hEl, hat⟩ := ht
  have hT := hE t w hEl hat
  have hγ : ∃ γ, IsPtRep X u u' w γ := by
    obtain ⟨γ, h1, -⟩ := hPR w (fun v => by rw [Gv_zhatO, Gv_ptC]; exact hT (X.pl v))
    exact ⟨γ, h1⟩
  exact ⟨Formalism.L2.SG.DataInst.phi_pos (isPtL_of_ptOfList hp), Formalism.L2.SG.Pf.n0_pos hc (ne_zero_of_totPos hT),
    nW_eq X u u' p w hp hγ hT hc⟩
end Formalism.L2.SG.WConst
