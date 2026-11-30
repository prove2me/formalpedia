-- Prove2me | Theorems.hex_1e.hex_b4.Thm_P2M_PI_VolStabSW_map_smulSub__24e11bcdb9fa
-- name    : P2M_PI_VolStabSW_map_smulSub__24e11bcdb9fa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T14:00:20.220234+00:00
-- url     : https://prove2.me/theorems/1eb4b089-77b1-5cc6-b773-cde69d2b4265
-- title:
--   P2 M PI Vol Stab SW map smul Sub  24e11bcdb9fa: P2 M PI Vol Stab SW map smul Sub  24e11bcdb9fa
-- statement:
--   The P2 M PI Vol Stab SW map smul Sub  24e11bcdb9fa construction uses the P2 M PI Vol Stab SW map smul Sub  24e11bcdb9fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensHH.lean#L182-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensHH.lean#L182-L193

import Mathlib
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_e2.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix

theorem P2M_PI_VolStabSW_map_smulSub__24e11bcdb9fa {K V X : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup X]
    [Module K X] (D : V →+ X) (hDs : ∀ (t : K) w, D (t • w) = t • D w) (t : K)
    (L : AddSubgroup V) : (smulSub t L).map D = smulSub t (L.map D) := by sorry

alias «PI».«VolStabSW».«map_smulSub'» := P2M_PI_VolStabSW_map_smulSub__24e11bcdb9fa
