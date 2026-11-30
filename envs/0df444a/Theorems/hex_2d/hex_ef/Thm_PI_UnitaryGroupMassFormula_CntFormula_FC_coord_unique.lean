-- Prove2me | Theorems.hex_2d.hex_ef.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_coord_unique
-- name    : PI.UnitaryGroupMassFormula.CntFormula.FC.coord_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:30.888129+00:00
-- url     : https://prove2.me/theorems/2def0a5b-f713-5233-ae96-b22fffe34706
-- title:
--   FC: coord unique
-- statement:
--   The FC construction uses the coord unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGFC.lean#L64-L69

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

theorem PI.UnitaryGroupMassFormula.CntFormula.FC.coord_unique {n : ℕ} {b : Fin n → V} (hb : LinearIndependent E b) {c c' : Fin n → E}
    (h : ∑ k, c k • b k = ∑ k, c' k • b k) : c = c' := by sorry
