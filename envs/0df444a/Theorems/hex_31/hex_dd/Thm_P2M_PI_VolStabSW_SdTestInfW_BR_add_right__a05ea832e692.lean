-- Prove2me | Theorems.hex_31.hex_dd.Thm_P2M_PI_VolStabSW_SdTestInfW_BR_add_right__a05ea832e692
-- name    : P2M_PI_VolStabSW_SdTestInfW_BR_add_right__a05ea832e692
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:59:28.845792+00:00
-- url     : https://prove2.me/theorems/31dd0ebd-c0a1-5f6c-9079-f87335fc67ab
-- title:
--   P2 M PI Vol Stab SW Sd Test Inf W BR add right  a05ea832e692: P2 M PI Vol Stab SW Sd Test Inf W BR add right  a05ea832e692
-- statement:
--   The P2 M PI Vol Stab SW Sd Test Inf W BR add right  a05ea832e692 construction uses the P2 M PI Vol Stab SW Sd Test Inf W BR add right  a05ea832e692 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/SdTestInf.lean#L257-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/SdTestInf.lean#L257-L259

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
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]

theorem P2M_PI_VolStabSW_SdTestInfW_BR_add_right__a05ea832e692 (σ : E →ₐ[F] E) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (X Y Y' : Fin n → Fin M → R ⊗[F] E) : BR R σ J X (Y + Y') = BR R σ J X Y + BR R σ J X Y' := by sorry

alias «PI».«VolStabSW».«SdTestInfW».«BR_add_right'» := P2M_PI_VolStabSW_SdTestInfW_BR_add_right__a05ea832e692
