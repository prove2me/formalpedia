-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.gaCong_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:12:35.718205+00:00
-- url     : https://prove2.me/submissions/252fed1e-dc46-49c4-91da-ddd7f4fe53f6

import Mathlib
import Definitions.hex_44.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetEqLeadMinorE
import Definitions.hex_f0.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerRight
import Theorems.hex_d3.hex_b9.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_corner_left
import Theorems.hex_2e.hex_80.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_corner_right
import Theorems.hex_af.hex_59.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_gDiag_corner
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_fa.hex_89.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_cj_cj
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_05.hex_05.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_block_cong
import Theorems.hex_c2.hex_ef.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_cjT_cjT
import Theorems.hex_62.hex_bb.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_gaLoc_blocks
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a5.hex_82.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_transpose
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.PCount
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution (hA : ∀ q, Agree δ M q) (p : PlF D) (hs : (M p).split = none) (T T' : D.host.E) (Z Z' : MatZ D)
    (L P : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep)
    (hL : ∀ i, L i (Fin.last D.R.rS) = if i = Fin.last D.R.rS then 1 else 0)
    (hP : ∀ j, P (Fin.last D.R.rS) j = if j = Fin.last D.R.rS then 1 else 0)
    (hLO : ∀ i j, L i j ∈ (M p).L.O) (hPO : ∀ i j, P i j ∈ (M p).L.O)
    (hLu : ∃ y ∈ (M p).L.O, L.det * y = 1) (hPu : ∃ y ∈ (M p).L.O, P.det * y = 1)
    (hX : ZhatLoc M δ p Z' = L * ZhatLoc M δ p Z * P) :
    ∃ A : Matrix (Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1)) (Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1)) (D.s.atP p).Ep,
      (∀ i j, A i j ∈ (M p).L.O) ∧ (∃ y ∈ (M p).L.O, A.det * y = 1) ∧
      GaPlus M δ p T T' Z' = (A.map (M p).L.cj).transpose * GaPlus M δ p T T' Z * A := by
  set cj : (D.s.atP p).Ep →+* (D.s.atP p).Ep := ((M p).L.cj : (D.s.atP p).Ep →+* (D.s.atP p).Ep) with hcj
  have hinv : ∀ x, cj (cj x) = x := fun x => (M p).L.cj_cj x
  refine ⟨Matrix.fromBlocks (cjT cj L) 0 0 P, ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O (M p).L _ (hLO j i)
    · exact (M p).L.O.zero_mem
    · exact (M p).L.O.zero_mem
    · exact hPO i j
  · obtain ⟨y, hy, hLy⟩ := hLu
    obtain ⟨z, hz, hPz⟩ := hPu
    refine ⟨cj y * z, (M p).L.O.mul_mem (Formalism.MainNotions.LocalModelPeriodLattices.cj_mem_O (M p).L _ hy) hz, ?_⟩
    rw [Matrix.det_fromBlocks_zero₂₁]
    have hd : (cjT cj L).det = cj L.det := by
      unfold cjT; rw [Matrix.det_transpose]; exact (RingHom.map_det cj L).symm
    rw [hd]
    calc cj L.det * P.det * (cj y * z) = cj (L.det * y) * (P.det * z) := by rw [map_mul]; ring
      _ = 1 := by rw [hLy, hPz, map_one, one_mul]
  · have e1 : GaPlus M δ p T T' Z' = GaLoc M δ p T T' Z' := by unfold GaPlus; rw [hs]
    have e2 : GaPlus M δ p T T' Z = GaLoc M δ p T T' Z := by unfold GaPlus; rw [hs]
    rw [e1, e2, gaLoc_blocks δ M hA, gaLoc_blocks δ M hA]
    show _ = cjT cj _ * _ * _
    refine (block_cong cj hinv _ _ _ _ _ _ _ _ ?_ ?_ ?_).symm
    · rw [cjT_cjT cj hinv, gDiag_corner]
      exact corner_left cj L hL (map_one cj) _
    · rw [cjT_cjT cj hinv, hX]
    · rw [gDiag_corner]
      exact corner_right cj P hP (map_one cj) _
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
