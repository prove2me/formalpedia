-- Prove2me | solution 1 for PI.SelfDualBridge.W.sdExists_of_sdEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:00:00.504746+00:00
-- url     : https://prove2.me/submissions/2357fbd2-58e1-4954-a936-448fd1ab8456

import Mathlib
import Definitions.hex_b2.hex_03.Def_Formalism_PeriodIntegrals_SelfDualBridge
import Definitions.hex_17.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_Development
import Definitions.hex_1e.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExAbs
import Definitions.hex_2e.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_AdditiveCharacterNontrivial
import Definitions.hex_bb.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdDual
import Definitions.hex_d5.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensTop
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5e.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualContinuity_ContinuousReTupSymm
import Theorems.hex_31.hex_cb.Thm_PI_SelfDualBridge_W_sd_trP
import Theorems.hex_56.hex_0f.Thm_PI_OmFibreUniq_W_Sd_additive_character_nontrivial
import Theorems.hex_6e.hex_22.Thm_PI_VolStabSW_SdUniqW_continuous_psiV
import Theorems.hex_72.hex_cd.Thm_PI_VolStabSW_SdUniqW_psiV_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SelfDualBridge PI.SelfDualBridge.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.Sd PI.OmFibreUniq.W.SdAbs
open PI.VolStabSW PI.VolStabSW.SdUniqW PI.VolStabSW.SdDualW PI.AdicCompletionValuation
open scoped TensorProduct
namespace PI.SelfDualBridge.W
theorem _root_.solution (h0 : PI.OmFibreUniq.W.SdEx) {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) (a : ℕ) (ι : Type) [Fintype ι] :
    PI.SelfDualBridge.SdExists σ J ψ v a ι := by
  intro hS
  obtain ⟨hCM, hJ, hψ, hstd⟩ := hS
  obtain ⟨h1, h2⟩ := h0 σ J ψ v a ⟨hCM, hJ, hψ, hstd⟩
  refine ⟨h1, h2, ?_⟩
  exact sd_trP v (psiV F ψ v) (continuous_psiV ψ hψ.1 v) (psiV_add ψ v) (fun r => hψ.2.1 _)
    (additive_character_nontrivial ψ v hψ hstd hCM.1) ι
end PI.SelfDualBridge.W
