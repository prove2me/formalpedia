-- Prove2me | Theorems.hex_0d.hex_fe.Thm_Formalism_IndefR_Fock_Skew_skew_core
-- name    : Formalism.IndefR.Fock.Skew.skew_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:18.310505+00:00
-- url     : https://prove2.me/theorems/0dfefc0a-5c9d-51a2-86f2-1a7aa7b30b5a
-- title:
--   Skew: skew core
-- statement:
--   The Skew construction uses the skew core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L83-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IntegralTranslate.lean#L83-L160

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.Skew.skew_core {ψ : AddChar (AF D.host.F) ℂ} (hstd : IsStdChar D ψ (-1)) {S T : HSp D} (μ : Measure (WO S T))
    (𝓕 : Set (WO S T)) [μ.IsAddHaarMeasure] (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) (h1 : μ 𝓕 = 1)
    (L : ℝ →+ WO S T) (f g df dg : WO S T → ℂ) (hf : IsThetaFunO ψ S T f) (hg : IsThetaFunO ψ S T g)
    (hdf : IsThetaFunO ψ S T df) (hdg : IsThetaFunO ψ S T dg)
    (hderf : ∀ x, HasDerivAt (fun t : ℝ => heisO ψ S T (L t) f x) (df x) 0)
    (hderg : ∀ x, HasDerivAt (fun t : ℝ => heisO ψ S T (L t) g x) (dg x) 0) :
    ∫ w in 𝓕, df w * starRingEnd ℂ (g w) ∂μ = -∫ w in 𝓕, f w * starRingEnd ℂ (dg w) ∂μ := by sorry
