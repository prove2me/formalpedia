-- Prove2me | Theorems.hex_27.hex_18.Thm_Formalism_IndefR_Fin_norm_sq_integral_eq
-- name    : Formalism.IndefR.Fin.norm_sq_integral_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:48.970208+00:00
-- url     : https://prove2.me/theorems/271893ec-ceb4-564f-93f0-8283e3cd11fe
-- title:
--   Fin: norm sq integral eq
-- statement:
--   The Fin construction uses the norm sq integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L279-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IntegrableOnOfPeriodic.lean#L279-L293

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)

theorem Formalism.IndefR.Fin.norm_sq_integral_eq (hψ : IsStdChar D ψ (-1)) {g g' : MO S T → ℂ} (hg : IsThetaFunO ψ S T g)
    (hg' : IsThetaFunO ψ S T g') (μ : Measure (MO S T)) (𝓕 : Set (MO S T)) (hμ : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ)
    (h : ∫⁻ w in 𝓕, ‖g w‖ₑ ^ 2 ∂μ = ∫⁻ w in 𝓕, ‖g' w‖ₑ ^ 2 ∂μ) :
    ∫ w in 𝓕, ‖g w‖ ^ 2 ∂μ = ∫ w in 𝓕, ‖g' w‖ ^ 2 ∂μ := by sorry
