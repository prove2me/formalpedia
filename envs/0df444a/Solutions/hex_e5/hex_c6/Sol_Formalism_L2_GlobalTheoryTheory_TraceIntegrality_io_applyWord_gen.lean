-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_applyWord_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:10.909729+00:00
-- url     : https://prove2.me/submissions/37482ec5-31ac-4b1f-b2f3-e7ce3740f8d3

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Theorems.hex_25.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_io_rowDiv_gen
import Theorems.hex_a2.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_applyWord_mem_dual_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] [Infinite R] {n : ℕ} (σ : Fin n → ℕ)
    (io : ↥(dualWeyl R n n σ) →ₗ[R] MvPolynomial (Fin (n + 1) × Fin n) R) (hio2 : RowNat R σ io)
    (w : List (Fin n × Fin n × ℕ)) (f : ↥(dualWeyl R n n σ))
    (hw : applyWord R w (f : MvPolynomial (Fin n × Fin n) R) ∈ dualWeyl R n n σ) :
    io ⟨_, hw⟩ = applyWord R (liftWord w) (io f) := by
  revert hw
  induction w with
  | nil => intro hw; rfl
  | cons x w ih =>
    intro hw
    have hw' := applyWord_mem_dual_gen R σ w _ f.2
    change io ⟨rowDiv R x.1 x.2.1 x.2.2 (applyWord R w (f : MvPolynomial (Fin n × Fin n) R)), hw⟩ =
      rowDiv R x.1.castSucc x.2.1.castSucc x.2.2 (applyWord R (liftWord w) (io f))
    rw [io_rowDiv_gen R σ io hio2 x.1 x.2.1 x.2.2 ⟨_, hw'⟩ hw, ih hw']
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
