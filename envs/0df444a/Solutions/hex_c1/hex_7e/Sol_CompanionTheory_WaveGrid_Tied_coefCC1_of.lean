-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Tied.coefCC1_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:12:19.97995+00:00
-- url     : https://prove2.me/submissions/76ef8976-15e0-441f-89f1-62f900555903

import Definitions.hex_fa.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TBBTie
import Definitions.hex_65.hex_8a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GapSizes
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Definitions.hex_4e.hex_db.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FamilyThroughDiscreteSeries
import Definitions.hex_b0.hex_44.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TypeHC
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
import Definitions.hex_40.hex_d9.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TiedNum
import Theorems.hex_7a.hex_82.Thm_CompanionTheory_WaveGrid_Tied_thrX_le_gapY
import Theorems.hex_77.hex_01.Thm_CompanionTheory_WaveGrid_Tied_fourth_power_le_gap
import Theorems.hex_66.hex_b5.Thm_CompanionTheory_WaveGrid_Tied_cube_le_gap
import Theorems.hex_ed.hex_78.Thm_CompanionTheory_WaveGrid_Coef_kfin_inCC
import Theorems.hex_f5.hex_ff.Thm_CompanionTheory_WaveGrid_Coef_thrX_nonneg
import Theorems.hex_f3.hex_ba.Thm_CompanionTheory_WaveGrid_Coef_thr_conv
import Theorems.hex_ce.hex_06.Thm_CompanionTheory_WaveGrid_kDecay_of_gap
import Theorems.hex_8d.hex_8a.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_inCC_mono
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Tied
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.Pf.BesselExpansion Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
open CompanionTheory.LimBd.Main (ZuckT CoefCC)
namespace CompanionTheory.WaveGrid.Tied
theorem _root_.solution {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {Ct : ℝ} (hCt : 0 ≤ Ct)
    (ht : ∀ n ε, 1 ≤ n → t n ε ≤ Ct * (n : ℝ) ^ 3) (hZ : ZuckT t) (hK : PI.KFinSmooth) (hC : CoefCC) :
    CoefCC1 (Ct + |Formalism.MainNotions.BigCellDensity.c3| + 2) := by
  intro k r L f _ hf hgap
  have hfK : CutBP.KFinDSCoef L.ε L.lam f := by
    obtain ⟨Pm, Qm, h1, h2, h3⟩ := hf
    exact ⟨L.Hs, _, _, _, L.σ, Pm, Qm, L.hlam, L.hσ, h1, h2, fun g _ => h3 g⟩
  have hc := abs_nonneg Formalism.MainNotions.BigCellDensity.c3
  have hX := thrX_nonneg k r
  have hY1 := thrX_le_gapY k r
  have hY2 := fourth_power_le_gap k r
  have hY3 := cube_le_gap k r
  have hm : (1 : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * r + 2))
  have h1 := ht (2 * r + k + 1) L.ε (by omega)
  have h2 := mul_le_mul_of_nonneg_left hY3 hCt
  have h3 := mul_le_mul_of_nonneg_left hY1 hc
  have hD := kDecay_of_gap hZ k r L.ε (X := |Formalism.MainNotions.BigCellDensity.c3| * thrX k r) (d := 0)
    (h := (Ct + |Formalism.MainNotions.BigCellDensity.c3| + 2) * gapY k r) (mul_nonneg hc hX) le_rfl (by nlinarith)
  have hg : PI.ZuckTensor.GapAtLeast L.ε L.lam ((Ct + |Formalism.MainNotions.BigCellDensity.c3| + 2) * gapY k r - 2 * 0) := by
    rw [mul_zero, sub_zero, gapY, ← mul_assoc]
    exact hgap
  exact JCx2.sq_inCC_mono (thr_conv k r (le_abs_self _) hc (by linarith)) le_rfl (kfin_inCC hK hC hD hg hfK 1)
end CompanionTheory.WaveGrid.Tied
