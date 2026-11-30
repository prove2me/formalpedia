-- Prove2me | Theorems.hex_0f.hex_fa.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_smulLat_mem
-- name    : PI.UnitaryGroupMassFormula.CntFormula.FC.smulLat_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:52:54.046013+00:00
-- url     : https://prove2.me/theorems/0ffa4edc-7d6f-5c0d-9aa2-99213107a247
-- title:
--   FC: smul Lat mem
-- statement:
--   The FC construction uses the smul Lat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean#L43-L62

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]

theorem PI.UnitaryGroupMassFormula.CntFormula.FC.smulLat_mem (H : Loc.HermSp M V) (c : E) (Λ : Submodule M.L.O V) (y : V) :
    y ∈ H.smulLat c Λ ↔ ∃ w ∈ Λ, y = c • w := by sorry
