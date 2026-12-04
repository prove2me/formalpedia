-- Prove2me | Theorems.hex_43.hex_dc.Thm_PI_UnitaryGroupMassFormula_FdegHpk_fdegOf_eq
-- name    : PI.UnitaryGroupMassFormula.FdegHpk.fdegOf_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:56:19.332545+00:00
-- url     : https://prove2.me/theorems/43dc69c7-01ec-5011-be97-deb814212b58
-- title:
--   Fdeg Hpk: fdeg Of eq
-- statement:
--   The Fdeg Hpk construction uses the fdeg Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L19-L43

import Mathlib
import Definitions.hex_3c.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeBoundOfHolomorphicContinuation
import Definitions.hex_f5.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselSquareIntegrable_SchurHpk
import Definitions.hex_61.hex_05.Def_Formalism_PeriodIntegrals_HCFdeg
import Definitions.hex_55.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeScaling_FdegScaleOf
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FdegHpk
open PI.UpqRep
variable {n : ℕ}

theorem PI.UnitaryGroupMassFormula.FdegHpk.fdegOf_eq {ε : Fin n → Bool} (μ : Measure (UJ ε)) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (d : ℝ) (w : H) (h : IsFdeg μ σ d) (hw : w ≠ 0) :
    fdegOf μ σ w = d := by sorry
