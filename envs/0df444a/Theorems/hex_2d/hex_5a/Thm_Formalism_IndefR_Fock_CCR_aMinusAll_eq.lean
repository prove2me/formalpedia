-- Prove2me | Theorems.hex_2d.hex_5a.Thm_Formalism_IndefR_Fock_CCR_aMinusAll_eq
-- name    : Formalism.IndefR.Fock.CCR.aMinusAll_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:44:22.278043+00:00
-- url     : https://prove2.me/theorems/2d5ac3c4-781b-5edf-8bd6-511de102dafc
-- title:
--   CCR: a Minus All eq
-- statement:
--   The CCR construction uses the a Minus All eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/RealPlaceImaginaryGeneratorReEqZero.lean#L96-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/RealPlaceImaginaryGeneratorReEqZero.lean#L96-L107

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.CCR
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.CCR.aMinusAll_eq {m n : ℕ} (hs : Mx D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)) (θ : InfFam D)
    (J : D.what₂.Tau → Matrix (Fin m) (Fin n) ℂ → Matrix (Fin m) (Fin n) ℂ)
    (B : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) (B' : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (k : FVar D m n)
    (f : Mx D m n → ℂ) :
    aMinusAll hs θ J B B' k f =
      (-((fockScale D k.1 : ℂ)⁻¹)) • dRho hs θ k.1 (unitMap (B k.1) (B' k.1) k.2.1 k.2.2) f +
        (-((fockScale D k.1 : ℂ)⁻¹) * Complex.I) • dRho hs θ k.1 (J k.1 (unitMap (B k.1) (B' k.1) k.2.1 k.2.2)) f := by sorry
