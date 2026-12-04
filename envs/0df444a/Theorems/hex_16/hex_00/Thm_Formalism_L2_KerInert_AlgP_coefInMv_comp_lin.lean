-- Prove2me | Theorems.hex_16.hex_00.Thm_Formalism_L2_KerInert_AlgP_coefInMv_comp_lin
-- name    : Formalism.L2.KerInert.AlgP.coefInMv_comp_lin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:35:41.909999+00:00
-- url     : https://prove2.me/theorems/160007db-b30b-5e05-89fc-cd24b300e1e4
-- title:
--   Alg P: coef In Mv comp lin
-- statement:
--   The Alg P construction uses the coef In Mv comp lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgTrans.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgTrans.lean#L95-L103

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
open Formalism.L2.KerInert.AlgP
variable {W : Type} [Fintype W] [DecidableEq W]

theorem Formalism.L2.KerInert.AlgP.coefInMv_comp_lin {ι : Type} [Fintype ι] [DecidableEq ι] (G : (ι → ℂ) → ℂ) (hG : AnalyticAt ℂ G 0)
    (g : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (M : IntermediateField ℚ ℂ) (hg : ∀ i j, LinearMap.toMatrix' g i j ∈ M)
    (h : CoefInMv G M) : CoefInMv (fun z => G (g z)) M := by sorry
