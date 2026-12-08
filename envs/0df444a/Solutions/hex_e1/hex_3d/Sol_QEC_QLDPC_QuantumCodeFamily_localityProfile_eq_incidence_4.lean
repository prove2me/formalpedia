-- Prove2me | solution 4 for QEC.QLDPC.QuantumCodeFamily.localityProfile_eq_incidence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:20.41858+00:00
-- url     : https://prove2.me/submissions/da4ec2d1-00c4-4867-9d22-552d37d39234

import Definitions.hex_2f.hex_cc.Def_QEC_Coding_QLDPC_FiniteQuditCheckPresentation
import Definitions.hex_74.hex_40.Def_QEC_Coding_QLDPC_QuantumCodeFamily
import Theorems.hex_7e.hex_a3.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_localityProfile_eq_incidence

set_option autoImplicit false
noncomputable section
open QEC QEC.QLDPC
universe u v w
open QEC.QLDPC.QuantumCodeFamily
variable {A : Type u} {ι : A → Type v} {κ : A → Type w}
variable [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Fintype (κ a)]
theorem solution (F : QuantumCodeFamily A ι κ) (a : A) :
    F.localityProfile a = (F.presentation a).incidence.localityProfile := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold F.localityProfile; try unfold F.presentation; try unfold incidence.localityProfile; first | rfl | ring | abel | norm_num | simp_all | grind)
