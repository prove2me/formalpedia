-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.qGen_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:42:06.645908+00:00
-- url     : https://prove2.me/submissions/339603f2-e2c6-4f4c-8eca-ec66189bc0c8

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_50.hex_8e.Thm_Formalism_IndefR_Fock_Der_qGen_add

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
variable {σ K : Type} [DecidableEq σ] [Fintype K] [DecidableEq K]
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (ι : K → σ) (M N : K → K → ℂ) (P P' : MvPolynomial σ ℂ) :
    qGen ι M N (P - P') = qGen ι M N P - qGen ι M N P' := by
  have h := qGen_add ι M N (P - P') P'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]
end Formalism.IndefR.Fock.Der
