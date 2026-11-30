-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_proof_91b11b2d20f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:42:31.006128+00:00
-- url     : https://prove2.me/submissions/9c930168-412d-4b88-81c6-6d7b35196674

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
import Theorems.hex_83.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_exists_clear_den_b844fbaee161
import Theorems.hex_93.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_arith_tr_cbb66e93233e
import Theorems.hex_d4.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_homog_tr_cbfc5e69af6f
import Theorems.hex_7c.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_nondeg_tr_4a26b99169ca
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_matActC_mem_mcPts_iff_f32e8931f314
import Theorems.hex_9e.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_hJ_tr_e372562447db
import Theorems.hex_4e.hex_89.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_resGram_datumTr_5f3a17f4f8af
import Theorems.hex_86.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_datumTr_m_e52d710acbf4
import Theorems.hex_a5.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isInvMat_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
theorem _root_.solution (hK : KrullDimMatAct.Statement) : HSMTransport.Statement := by
  intro D Ω _ _ κ _ d B hB
  classical
  obtain ⟨B', hBB', hB'B⟩ := isInvMat_mul hB
  obtain ⟨c, hc, hcl⟩ := exists_clear_den B'
  choose M hM using hcl
  have hhom := homog_tr d M
  have hnd := nondeg_tr d (B := B) hB'B hc hM
  have hJ' := hJ_tr d hBB' hB'B hc hM
  have hPx := matActC_mem_mcPts_iff d hB
  refine ⟨datumTr d B B' hBB' hB'B hB c hc M hM _ rfl _ hhom hnd hPx hJ' (arith_tr hK d hB hB'B), rfl,
    datumTr_m d B B' hBB' hB'B hB c hc M hM _ rfl _ hhom hnd hPx hJ' _,
    fun n r b => resGram_datumTr d B B' hBB' hB'B hB c hc M hM _ rfl _ hhom hnd hPx hJ' _ n r b⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
