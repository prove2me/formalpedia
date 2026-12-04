-- Prove2me | Theorems.hex_03.hex_3b.Thm_CompanionTheory_D_Upq_Coef_fdegHpk_gap
-- name    : CompanionTheory.D.Upq.Coef.fdegHpk_gap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:12:05.68007+00:00
-- url     : https://prove2.me/theorems/033b9ece-da36-5f91-9fd6-9551eb7acf68
-- title:
--   Coef: fdeg Hpk gap
-- statement:
--   The Coef construction uses the fdeg Hpk gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/HeckeCoefficientDegrees/DegreeHcOfGoodPresentFamily.lean#L53-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/HeckeCoefficientDegrees/DegreeHcOfGoodPresentFamily.lean#L53-L96

import Mathlib
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Definitions.hex_a3.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDegG
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_d9.hex_47.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_NormDeg
import Definitions.hex_44.hex_14.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_DegreeHcOfGoodPresentFamily
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open PI.UpqRep PI.UnitaryGroupMassFormula.FdegHpk

theorem CompanionTheory.D.Upq.Coef.fdegHpk_gap (k r : ℕ) (hk : 1 ≤ k) (ε : Fin (2 * r + k + 1) → Bool)
    (μG : Measure (Formalism.QuantumDeterminants.Mt k r))
    (hG : PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) μG) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Formalism.FourierDecayAlt.ThreeDimData.Mx k r → (H →L[ℂ] H)) (w : H),
      Formalism.QuantumDeterminants.IsHCParam lam → IsDSHpk k r ε lam σ → Formalism.QuantumDeterminants.GapAtLeast ε lam h →
      120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ h → w ≠ 0 →
      PI.BesselPeriodGGP.fdegH μG σ w = C * fdegHC lam := by sorry
