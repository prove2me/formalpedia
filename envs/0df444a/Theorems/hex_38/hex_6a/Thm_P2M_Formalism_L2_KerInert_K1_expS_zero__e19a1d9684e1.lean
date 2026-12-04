-- Prove2me | Theorems.hex_38.hex_6a.Thm_P2M_Formalism_L2_KerInert_K1_expS_zero__e19a1d9684e1
-- name    : P2M_Formalism_L2_KerInert_K1_expS_zero__e19a1d9684e1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:42:29.370469+00:00
-- url     : https://prove2.me/theorems/386a64bd-3048-5aeb-af56-4e73119d82e8
-- title:
--   P2 M Formalism L2 Ker Inert K1 exp S zero  e19a1d9684e1: P2 M Formalism L2 Ker Inert K1 exp S zero  e19a1d9684e1
-- statement:
--   The P2 M Formalism L2 Ker Inert K1 exp S zero  e19a1d9684e1 construction uses the P2 M Formalism L2 Ker Inert K1 exp S zero  e19a1d9684e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L55-L57

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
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

theorem P2M_Formalism_L2_KerInert_K1_expS_zero__e19a1d9684e1 {σ : Type} : expS p (0 : MvPowerSeries σ (K0 p)) = 1 := by sorry

alias «Formalism».«L2».«KerInert».«K1».«expS_zero'» := P2M_Formalism_L2_KerInert_K1_expS_zero__e19a1d9684e1
