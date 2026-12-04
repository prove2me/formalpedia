-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.trEv_repS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:09:40.911654+00:00
-- url     : https://prove2.me/submissions/fea31334-596e-4afe-8f37-898e147f831f

import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Definitions.hex_ca.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrExistsOfRestS
import Theorems.hex_8a.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_Br_bZg_isUnitS
import Theorems.hex_44.hex_b2.Thm_Formalism_L2_Forms_atInf_inv_isUnit
import Theorems.hex_2e.hex_50.Thm_Formalism_L2_Forms_exists_change
import Theorems.hex_9a.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_Br_trEv_eqS
import Theorems.hex_aa.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_Br_val_repS
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix MvPolynomial NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (B' : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E) (hB' : IsUnit B'.det)
    (φ : Fn D u D.R.m) (hφ : φ ∈ (D.fm u).Fi D.R.m) (c : (D.fm u).clsP) :
    ∃ Q ∈ Formalism.L2.Forms.CSpan ((D.fm u).lam D.R.m), trEvS Tf c (φ ((D.fm u).til c)) =
      fnOf _ (shiftOf (lamT u D.R.m)) (atInf (embT D) (bZg u Tf.til.z0 B')⁻¹) Q := by
  obtain ⟨P, hP, hv⟩ := val_repS Tf φ hφ c
  have hM : trEvS Tf c (φ ((D.fm u).til c)) = fnOf _ (shiftOf (lamT u D.R.m)) (mZ u Tf.til.z0) P := by
    funext y
    rw [trEv_eqS, hv, Equiv.apply_symm_apply]
  have hU := atInf_inv_isUnit _ (bZg_isUnitS Tf B' hB')
  rw [hM]
  exact exists_change _ _ _ _ _ hU P hP
end Formalism.L2.GlobalTheoryTheory.Br
