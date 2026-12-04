-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.det_gr_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:58:53.55498+00:00
-- url     : https://prove2.me/submissions/884abac4-a2b9-4a34-9c61-25d6ab31a19b

import Mathlib
import Definitions.hex_73.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRa
import Definitions.hex_34.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolIdxK
import Definitions.hex_6f.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_BaseLatticeLe
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_12.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FinrankSpanLb
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Theorems.hex_1f.hex_51.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_gr_change
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
open Formalism.L2.SG.Pf.NcReal.JX.CovB.IdxK
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
theorem _root_.solution {N : ℕ} (w w' : Fin N → (VS D).V) (A : Matrix (Fin N) (Fin N) ℤ)
    (hw : ∀ j, w' j = ∑ i, A i j • w i) :
    (Gr w').det = ((A.det : ℤ) : ℚ) ^ 2 * (Gr w).det := by
  have h : (A.map (Int.cast : ℤ → ℚ)).det = ((A.det : ℤ) : ℚ) := ((Int.castRingHom ℚ).map_det A).symm
  rw [gr_change w w' A hw, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h]
  ring
end Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
