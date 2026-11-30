-- Prove2me | Theorems.hex_2e.hex_cb.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_count_coe_eq_multiplicity
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.count_coe_eq_multiplicity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:57.24453+00:00
-- url     : https://prove2.me/theorems/2ecb9486-b5b7-570b-a8d1-7939be86408a
-- title:
--   R6: count coe eq multiplicity
-- statement:
--   The R6 construction uses the count coe eq multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CountCoeEqMultiplicity.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CountCoeEqMultiplicity.lean#L10-L14

import Mathlib
import Definitions.hex_77.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_VFEqEmultiplicity
import Definitions.hex_92.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountCoeEqMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.count_coe_eq_multiplicity {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) {I : Ideal R} (hI : I ≠ ⊥) :
    FractionalIdeal.count K v (I : FractionalIdeal (nonZeroDivisors R) K) = (multiplicity v.asIdeal I : ℤ) := by sorry
