-- Prove2me | solution 2 for GlobalTheory.TopExt.crd_extM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:09.542684+00:00
-- url     : https://prove2.me/submissions/67bfbe86-6097-40d6-b531-1bb6ce866aaa

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
variable {R : Type} [CommRing R] {n r : ℕ} (P : Matrix (Fin n) (Fin r) R) (Q : Matrix (Fin r) (Fin n) R)
  (h : Matrix (Fin r) (Fin r) R)
namespace GlobalTheory.TopExt
theorem _root_.solution {c : ℕ} (C : Matrix (Fin c) (Fin n) R) (hC : C * P = 0) : C * extM P Q h = C := by
  rw [extM, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC, Matrix.zero_mul, Matrix.zero_mul,
    add_zero]
end GlobalTheory.TopExt
