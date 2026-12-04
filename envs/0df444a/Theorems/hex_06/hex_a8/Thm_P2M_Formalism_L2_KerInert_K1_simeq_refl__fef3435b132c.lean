-- Prove2me | Theorems.hex_06.hex_a8.Thm_P2M_Formalism_L2_KerInert_K1_simeq_refl__fef3435b132c
-- name    : P2M_Formalism_L2_KerInert_K1_simeq_refl__fef3435b132c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:41:03.948711+00:00
-- url     : https://prove2.me/theorems/06a8cfe7-661c-5d6e-bdbf-d5b694e2b02a
-- title:
--   P2 M Formalism L2 Ker Inert K1 simeq refl  fef3435b132c: P2 M Formalism L2 Ker Inert K1 simeq refl  fef3435b132c
-- statement:
--   The P2 M Formalism L2 Ker Inert K1 simeq refl  fef3435b132c construction uses the P2 M Formalism L2 Ker Inert K1 simeq refl  fef3435b132c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L80-L82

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

theorem P2M_Formalism_L2_KerInert_K1_simeq_refl__fef3435b132c {ι : Type} [Finite ι] (f : MvPowerSeries ι (K0 p)) : Simeq p f f := by sorry

alias «Formalism».«L2».«KerInert».«K1».«simeq_refl'» := P2M_Formalism_L2_KerInert_K1_simeq_refl__fef3435b132c
