-- Prove2me | solution 3 for QEC.QLDPC.QuantumCodeFamily.localityProfile_eq_incidence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:05:55.323824+00:00
-- url     : https://prove2.me/submissions/b1a0ae12-4428-411c-b3b1-912e8262c423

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
