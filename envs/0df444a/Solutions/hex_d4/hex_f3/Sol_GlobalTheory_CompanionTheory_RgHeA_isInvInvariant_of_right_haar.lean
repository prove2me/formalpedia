-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgHeA.isInvInvariant_of_right_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:27.779583+00:00
-- url     : https://prove2.me/submissions/3a3a5abc-490b-4a3a-9dbb-40d74d2f24d7

import Mathlib
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientOrthogonalityRelation
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_1a.hex_a0.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_inv_apply
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_03.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_inv
import Theorems.hex_9a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_inv
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.RgHeA
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA
namespace GlobalTheory.CompanionTheory.RgHeA
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  haveI : IsFiniteMeasureOnCompacts μ.inv :=
    ⟨fun K hK => by rw [Measure.inv_apply]; exact hK.inv.measure_lt_top⟩
  obtain ⟨c, hc⟩ : ∃ c : NNReal, μ.inv = c • μ := ⟨_, Measure.isMulLeftInvariant_eq_smul μ.inv μ⟩
  have hsq : μ = (c * c) • μ := by
    calc μ = μ.inv.inv := (Measure.inv_inv μ).symm
      _ = (c • μ).inv := by rw [hc]
      _ = c • μ.inv := by rw [Measure.inv_def, Measure.inv_def, Measure.map_smul]
      _ = (c * c) • μ := by rw [hc, smul_smul]
  let K := Classical.arbitrary (TopologicalSpace.PositiveCompacts G)
  have hpos : μ K ≠ 0 := (Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have hfin : μ K ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hK : μ K = ((c * c) • μ) K := by rw [← hsq]
  rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply] at hK
  have h1 : ((c * c : NNReal) : ENNReal) = 1 :=
    ((ENNReal.mul_left_inj hpos hfin).1 (by rw [one_mul]; exact hK.symm))
  have hcc : (c : ℝ) * c = 1 := by exact_mod_cast ENNReal.coe_eq_one.1 h1
  have hc1 : c = 1 := by
    have : (c : ℝ) = 1 := by nlinarith [c.coe_nonneg]
    exact_mod_cast this
  exact ⟨by rw [hc, hc1, one_smul]⟩
end GlobalTheory.CompanionTheory.RgHeA
