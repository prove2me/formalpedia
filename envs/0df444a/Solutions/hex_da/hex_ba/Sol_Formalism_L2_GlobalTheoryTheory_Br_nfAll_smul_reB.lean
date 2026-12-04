-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.nfAll_smul_reB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:29:52.197193+00:00
-- url     : https://prove2.me/submissions/e223b17e-f256-4835-b119-5bb53ea43e9d

import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Theorems.hex_89.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_nfAll_smul_self_re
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (a : ℂ) (p : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    (Formalism.L2.Forms.nfAll lam (a • p) (a • p)).re = ‖a‖ ^ 2 * (Formalism.MainNotions.product_first_zeroth_parts.nfAll lam p p).re :=
  Formalism.L2.GlobalTheoryTheory.ColValS.nfAll_smul_self_re lam a p
end Formalism.L2.GlobalTheoryTheory.Br
