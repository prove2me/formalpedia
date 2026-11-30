-- Prove2me | Theorems.hex_0b.hex_b3.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_gram_act
-- name    : PI.UnitaryGroupMassFormula.LocDensCorank.gram_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:33.924075+00:00
-- url     : https://prove2.me/theorems/0bb3a6a0-3c8e-5265-8780-7b31c8f3bd99
-- title:
--   Loc Dens Corank: gram act
-- statement:
--   The Loc Dens Corank construction uses the gram act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean#L105-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/CongruenceDensity.lean#L105-L139

import Mathlib
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_ef.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFL
import Definitions.hex_2c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlbHZeroRight
import Definitions.hex_49.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
open Formalism.MainNotions.S
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem PI.UnitaryGroupMassFormula.LocDensCorank.gram_act (H : Loc.HermSp M V) (ϖE : E) {ι : Type} [Fintype ι]
    (P : Matrix ι ι M.L.O) (G : Matrix ι ι E) {v : ι → V}
    (hv : ∀ a b, H.h (v b) (v a) - G a b ∈ Submodule.span M.L.O {ϖE}) (a b : ι) :
    H.h (act P v b) (act P v a) -
        (((P.map M.L.O.subtype).map M.L.cj).transpose * G * P.map M.L.O.subtype) a b
      ∈ Submodule.span M.L.O {ϖE} := by sorry
