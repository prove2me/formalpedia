-- Prove2me | Theorems.hex_2f.hex_af.Thm_P2M_PI_VolStabSW_SdTestInfW_continuous_psiInf__f949c00eefa3
-- name    : P2M_PI_VolStabSW_SdTestInfW_continuous_psiInf__f949c00eefa3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:59:34.982389+00:00
-- url     : https://prove2.me/theorems/2faf6666-a661-55e1-ad7b-61e2cbfcd9ad
-- title:
--   P2 M PI Vol Stab SW Sd Test Inf W continuous psi Inf  f949c00eefa3: P2 M PI Vol Stab SW Sd Test Inf W continuous psi Inf  f949c00eefa3
-- statement:
--   The P2 M PI Vol Stab SW Sd Test Inf W continuous psi Inf  f949c00eefa3 construction uses the P2 M PI Vol Stab SW Sd Test Inf W continuous psi Inf  f949c00eefa3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/SdTestInf.lean#L298-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/SdTestInf.lean#L298-L302

import Mathlib
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_11.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfAll
import Definitions.hex_24.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedPowerSeriesLemmas
import Definitions.hex_fd.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdTestInf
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
open PI.VolStabSW.SdTestInfW
open MeasureTheory Complex Filter Topology
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation PI.VolFromSW SdUniqW

theorem P2M_PI_VolStabSW_SdTestInfW_continuous_psiInf__f949c00eefa3 {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ)
    (hψ : Continuous ψ) : Continuous (psiInf F ψ) := by sorry

alias «PI».«VolStabSW».«SdTestInfW».«continuous_psiInf'» := P2M_PI_VolStabSW_SdTestInfW_continuous_psiInf__f949c00eefa3
