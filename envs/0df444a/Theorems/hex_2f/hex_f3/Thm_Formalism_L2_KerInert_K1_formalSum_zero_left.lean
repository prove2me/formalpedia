-- Prove2me | Theorems.hex_2f.hex_f3.Thm_Formalism_L2_KerInert_K1_formalSum_zero_left
-- name    : Formalism.L2.KerInert.K1.formalSum_zero_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:42:30.800787+00:00
-- url     : https://prove2.me/theorems/2ff30436-aa96-5e00-9f72-e66db874d736
-- title:
--   K1: formal Sum zero left
-- statement:
--   The K1 construction uses the formal Sum zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L600-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L600-L616

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_10.hex_ad.Thm_Formalism_HermitianLattices_WeilRepresentation_CocycleEighthPower_sub2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.K1.formalSum_zero_left {σ : Type} [Finite σ] {be : MvPowerSeries (Fin 2) (K0 p)} (hB : BeProp p be)
    (y : MvPowerSeries σ (K0 p)) (hy : MvPowerSeries.constantCoeff y = 0) : sub2 p be 0 y = 0 := by sorry
