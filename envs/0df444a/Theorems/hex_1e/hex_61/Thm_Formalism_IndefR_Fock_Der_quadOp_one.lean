-- Prove2me | Theorems.hex_1e.hex_61.Thm_Formalism_IndefR_Fock_Der_quadOp_one
-- name    : Formalism.IndefR.Fock.Der.quadOp_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:40.609201+00:00
-- url     : https://prove2.me/theorems/1e616265-cb04-5cca-9085-679dd1edb4eb
-- title:
--   Der: quad Op one
-- statement:
--   The Der construction uses the quad Op one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L189-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L189-L194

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

theorem Formalism.IndefR.Fock.Der.quadOp_one (τ : D.what₂.Tau) (sS BS XS : Matrix (Fin n) (Fin n) ℂ) (sT BT XT : Matrix (Fin m) (Fin m) ℂ)
    (pS pT : ℕ) : quadOp τ sS BS XS sT BT XT pS pT (1 : MvPolynomial (FVar D m n) ℂ) =
      ∑ k : Fin m × Fin n, ∑ l : Fin m × Fin n,
        MvPolynomial.C (nCoef sS BS XS sT BT XT pS pT k l / 2) * MvPolynomial.X (τ, k.1, k.2) *
          MvPolynomial.X (τ, l.1, l.2) := by sorry
