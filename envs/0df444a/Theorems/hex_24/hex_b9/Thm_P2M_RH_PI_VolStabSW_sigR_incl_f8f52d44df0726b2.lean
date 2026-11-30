-- Prove2me | Theorems.hex_24.hex_b9.Thm_P2M_RH_PI_VolStabSW_sigR_incl_f8f52d44df0726b2
-- name    : P2M_RH_PI_VolStabSW_sigR_incl_f8f52d44df0726b2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:32:19.725888+00:00
-- url     : https://prove2.me/theorems/24b990a4-f539-5efd-a38e-bac4cb23a5ee
-- title:
--   P2 M RH PI Vol Stab SW sig R incl f8f52d44df0726b2: P2 M RH PI Vol Stab SW sig R incl f8f52d44df0726b2
-- statement:
--   The P2 M RH PI Vol Stab SW sig R incl f8f52d44df0726b2 construction uses the P2 M RH PI Vol Stab SW sig R incl f8f52d44df0726b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensCnt.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensCnt.lean#L19-L22

import Mathlib
import Definitions.hex_bb.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntL
import Definitions.hex_bc.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntD
import Definitions.hex_41.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCntQ
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_74.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensCnt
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
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {σ : E →ₐ[F] E} (A : AntiB F E σ)

theorem P2M_RH_PI_VolStabSW_sigR_incl_f8f52d44df0726b2 (e : E) : sigR (Fv F v) σ (inclR (Fv F v) e) = inclR (Fv F v) (σ e) := by sorry

alias «PI».«VolStabSW».«sigR_incl» := P2M_RH_PI_VolStabSW_sigR_incl_f8f52d44df0726b2
