-- Prove2me | Theorems.hex_06.hex_34.Thm_P2M_RH_PI_OmLocU_unif_ne_zero_b2d2226db4b46d94
-- name    : P2M_RH_PI_OmLocU_unif_ne_zero_b2d2226db4b46d94
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:44:55.746394+00:00
-- url     : https://prove2.me/theorems/06345c34-d3ce-543b-bcc0-e638dbdeb3ea
-- title:
--   P2 M RH PI Om Loc U unif ne zero b2d2226db4b46d94: P2 M RH PI Om Loc U unif ne zero b2d2226db4b46d94
-- statement:
--   The P2 M RH PI Om Loc U unif ne zero b2d2226db4b46d94 construction uses the P2 M RH PI Om Loc U unif ne zero b2d2226db4b46d94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/PairHermZeroRight.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/PairHermZeroRight.lean#L63-L66

import Mathlib
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_5a.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_VolSqMulIndex
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_36.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExistsUnifFv
import Definitions.hex_1e.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_PairHermZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.VolStabSW
  PI.VolStabSW.SdUniqW PI.VolStabSW.LatFactsW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_RH_PI_OmLocU_unif_ne_zero_b2d2226db4b46d94 {ϖ : Fv F v} (h : IsUnif v ϖ) : ϖ ≠ 0 := by sorry

alias «PI».«OmLocU».«unif_ne_zero» := P2M_RH_PI_OmLocU_unif_ne_zero_b2d2226db4b46d94
