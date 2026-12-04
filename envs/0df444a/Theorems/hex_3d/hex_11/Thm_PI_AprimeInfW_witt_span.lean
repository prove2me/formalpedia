-- Prove2me | Theorems.hex_3d.hex_11.Thm_PI_AprimeInfW_witt_span
-- name    : PI.AprimeInfW.witt_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:54:28.758066+00:00
-- url     : https://prove2.me/theorems/3d112da7-9553-5c42-9aad-b25a569210e4
-- title:
--   Aprime Inf W: witt span
-- statement:
--   The Aprime Inf W construction uses the witt span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/WittNr.lean#L17-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/WittNr.lean#L17-L85

import Mathlib
import Definitions.hex_8e.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacOneOfCharts
import Definitions.hex_f1.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SqChartCore
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
import Definitions.hex_07.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInv
import Definitions.hex_99.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittNr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open Matrix
variable {A : Type} [CommRing A] (σ : A →+* A) {m M : Type} [Fintype m] [DecidableEq m] [Fintype M] [DecidableEq M]

theorem PI.AprimeInfW.witt_span (hσ : ∀ x, σ (σ x) = x) (K : Matrix M M A) (hK : Formalism.UG.cT σ K = K) (Y : Matrix m M A)
    (Gi : Matrix m m A) (hGi1 : Gi * (Y.map σ * K * Yᵀ) = 1) (hGi2 : (Y.map σ * K * Yᵀ) * Gi = 1)
    (e : Matrix m m A) (he : Formalism.UG.cT σ e * (Y.map σ * K * Yᵀ) * e = Y.map σ * K * Yᵀ) :
    ∃ h h' : Matrix M M A, h * h' = 1 ∧ h' * h = 1 ∧ Formalism.UG.cT σ h * K * h = K ∧ Y * hᵀ = eᵀ * Y := by sorry
