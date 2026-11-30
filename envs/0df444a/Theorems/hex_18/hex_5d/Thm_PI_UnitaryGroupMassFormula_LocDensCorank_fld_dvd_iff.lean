-- Prove2me | Theorems.hex_18.hex_5d.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_fld_dvd_iff
-- name    : PI.UnitaryGroupMassFormula.LocDensCorank.fld_dvd_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:46.509207+00:00
-- url     : https://prove2.me/theorems/185dc531-8f08-593a-ad3a-d50130c59c80
-- title:
--   Loc Dens Corank: fld dvd iff
-- statement:
--   The Loc Dens Corank construction uses the fld dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/FieldCountHolds.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/FieldCountHolds.lean#L15-L30

import Mathlib
import Definitions.hex_da.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardCount
import Definitions.hex_c9.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalDensityIntegral
import Definitions.hex_21.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResidueFieldCount
import Definitions.hex_49.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlatBasisOf
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_f7.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_FieldCountHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
open Formalism.MainNotions.S ValuativeRel PI.UnitaryGroupMassFormula.CntFormula
open Classical

theorem PI.UnitaryGroupMassFormula.LocDensCorank.fld_dvd_iff {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
    [TopologicalSpace E] (L : Loc.LocE F E) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (a : 𝒪[F]) :
    (∃ z ∈ L.O, algebraMap F E (a : F) = algebraMap F E (ϖ : F) * z) ↔ ϖ ∣ a := by sorry
