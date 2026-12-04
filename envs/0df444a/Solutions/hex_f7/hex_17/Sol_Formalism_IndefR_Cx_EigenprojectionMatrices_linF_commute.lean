-- Prove2me | solution 1 for Formalism.IndefR.Cx.EigenprojectionMatrices.linF_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:11:32.001456+00:00
-- url     : https://prove2.me/submissions/9fc7eb0b-aea8-403e-be26-ffb287e16eb3

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {n d : ℕ} {I : Type}
namespace Formalism.IndefR.Cx.EigenprojectionMatrices
theorem _root_.solution {M M' : Matrix (Fin n) (Fin n) ℂ} (h : M * M' = M' * M) :
    Commute (Matrix.toLin' M) (Matrix.toLin' M') := by
  have h2 := congrArg Matrix.toLin' h
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul] at h2
  exact h2
end Formalism.IndefR.Cx.EigenprojectionMatrices
