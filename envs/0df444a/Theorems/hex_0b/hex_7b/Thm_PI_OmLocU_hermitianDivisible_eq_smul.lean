-- Prove2me | Theorems.hex_0b.hex_7b.Thm_PI_OmLocU_hermitianDivisible_eq_smul
-- name    : PI.OmLocU.hermitianDivisible_eq_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:46:28.982587+00:00
-- url     : https://prove2.me/theorems/0b7b1c91-0102-59af-8115-2fa9bd2152f5
-- title:
--   Om Loc U: hermitian Divisible eq smul
-- statement:
--   The Om Loc U construction uses the hermitian Divisible eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/PairHermZeroRight.lean#L96-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/PairHermZeroRight.lean#L96-L112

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
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))

theorem PI.OmLocU.hermitianDivisible_eq_smul {a : ℕ} {ϖ : Fv F v} (hϖ : ϖ ≠ 0) :
    HermP v σ a ϖ = (smulSub ϖ (HO σ v a) : Set (HermR (Fv F v) σ a)) := by sorry
