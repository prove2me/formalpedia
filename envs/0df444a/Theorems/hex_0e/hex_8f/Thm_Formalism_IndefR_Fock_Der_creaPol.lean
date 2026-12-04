-- Prove2me | Theorems.hex_0e.hex_8f.Thm_Formalism_IndefR_Fock_Der_creaPol
-- name    : Formalism.IndefR.Fock.Der.creaPol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:43:00.652516+00:00
-- url     : https://prove2.me/theorems/0e8ff4fb-8315-522b-a279-ca4de95c470e
-- title:
--   Der: crea Pol
-- statement:
--   The Der construction uses the crea Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L211-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L211-L239

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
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
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.Der.creaPol (hF : FCoordFacts) {pS pT : ℕ} {GS sS BS : Matrix (Fin n) (Fin n) ℂ}
    {GT sT BT : Matrix (Fin m) (Fin m) ℂ} (hS : IsONBasis GS sS BS pS) (hT : IsONBasis GT sT BT pT)
    (τ : D.what₂.Tau) (i : Fin m) (c : Fin n) (P : MvPolynomial (FVar D m n) ℂ) :
    MvPolynomial.C ((fockScale D τ : ℂ)⁻¹) * dzPol τ BS BT pS pT (unitMap BS BT i c) P +
      MvPolynomial.C (-((fockScale D τ : ℂ)⁻¹) * Complex.I) *
        dzPol τ BS BT pS pT (cplxO sS sT (unitMap BS BT i c)) P =
      MvPolynomial.X (τ, i, c) * P := by sorry
