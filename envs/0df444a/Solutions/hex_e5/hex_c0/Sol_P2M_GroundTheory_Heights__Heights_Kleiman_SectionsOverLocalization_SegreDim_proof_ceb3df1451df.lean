-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreDim_proof_ceb3df1451df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:36:59.160136+00:00
-- url     : https://prove2.me/submissions/1e0bee38-e9b9-4486-a3d3-2431df9a510a

import Mathlib
import Definitions.hex_ae.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideRest
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_ae.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RelDimMIdealOverEqTrdeg
import Theorems.hex_9a.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_mIdealOver_eq_trdeg_c22ca5eab55e
import Theorems.hex_8c.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_le_segre_a7e2bbf223bb
import Theorems.hex_7f.hex_53.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_adm_0ab180ca58f9
import Theorems.hex_e8.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreVec_ne_zero_238326348728
import Theorems.hex_f0.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_diag_le_651d04624726


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreDim
theorem _root_.solution : SegreDim.Statement := by
  intro F _ K _ _ ι _ Ω _ _ y hy
  choose c hc using hy
  obtain ⟨t, ht, hrel⟩ := relDim_mIdealOver_eq_trdeg (F := F) y c hc
  obtain ⟨t', ht', hrel'⟩ := relDim_mIdealOver_eq_trdeg (F := F) (segreJoin y) (segreChart c c)
    (segreChart_adm y (segreVec_ne_zero y hc) hc)
  have heq : chartRingOver F (segreJoin y) (segreChart c c) = chartRingOver F y c :=
    le_antisymm (segre_diag_le (S := F) y c) (chartRingOver_le_segre (S := F) y c c)
  rw [heq, ht] at ht'
  have htt : t = t' := by exact_mod_cast ht'
  rw [hrel, hrel', htt]
end SegreDim
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
