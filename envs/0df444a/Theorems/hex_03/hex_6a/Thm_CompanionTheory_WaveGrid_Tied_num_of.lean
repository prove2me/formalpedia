-- Prove2me | Theorems.hex_03.hex_6a.Thm_CompanionTheory_WaveGrid_Tied_num_of
-- name    : CompanionTheory.WaveGrid.Tied.num_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:11:28.458626+00:00
-- url     : https://prove2.me/theorems/036aa477-23e6-5ab2-85ef-45675c20f42c
-- title:
--   Tied: num of
-- statement:
--   The Tied construction uses the num of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/TiedNum.lean#L115-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/TiedNum.lean#L115-L131

import Definitions.hex_fa.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TBBTie
import Definitions.hex_65.hex_8a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GapSizes
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Definitions.hex_4e.hex_db.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FamilyThroughDiscreteSeries
import Definitions.hex_b0.hex_44.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TypeHC
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
import Definitions.hex_40.hex_d9.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TiedNum
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
variable {k r : ℕ}

theorem CompanionTheory.WaveGrid.Tied.num_of (hk : 1 ≤ k) {lam : Fin (2 * r + k + 1) → ℝ} {u : ℕ → ℝ} {b bv ga h : ℝ} {q0 : ℕ}
    (hlam : IsHCParam lam) (hu : HypType k r lam u b)
    (hc : ∀ a : Fin (2 * r + k + 1), a.val + 1 < k → 0 ≤ lam a ∧ lam a ≤ bv / 8)
    (hn : ∀ a : Fin (2 * r + k + 1), k ≤ a.val + 1 → -2 * bv ≤ lam a ∧ lam a ≤ -bv) (hb : ∀ a, |lam a| ≤ b)
    (hg : AllGaps lam ga) (hh : GapAtLeast (PI.BesselPeriodGGP.eps48 k r) lam h) (hok : ThreeDimData.GapOK k r (h / 4))
    (h1 : 100 * ((q0 : ℝ) + 1) ≤ ga) (h2 : 100 * ((q0 : ℝ) + 1) ≤ h)
    (h3 : 10 ^ 6 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7 ≤ bv) : BranchingSupport.Num k r lam u b bv ga h q0 := by sorry
