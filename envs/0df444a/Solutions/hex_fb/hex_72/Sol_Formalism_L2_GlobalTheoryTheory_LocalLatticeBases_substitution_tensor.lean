-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:14:25.914231+00:00
-- url     : https://prove2.me/submissions/a51240c0-6dfa-4943-bb65-3aa1e88cf881

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_52.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_substitution_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (o : ι → Matrix (Fin N) (Fin N) ℂ) (f : ι → MvPolynomial (Fin N × Fin N) ℂ) :
    subP o (Formalism.L2.Forms.ten f) = Formalism.L2.Forms.ten (fun τ => Formalism.GradedWeylDivisibility.rowAct ℂ (o τ) (f τ)) := by
  unfold Formalism.L2.Forms.ten
  rw [map_prod]
  exact Finset.prod_congr rfl fun τ _ => substitution_rename o τ (f τ)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
