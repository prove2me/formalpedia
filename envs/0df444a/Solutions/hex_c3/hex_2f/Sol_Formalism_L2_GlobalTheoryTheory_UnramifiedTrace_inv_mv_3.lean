-- Prove2me | solution 3 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.inv_mv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:03:03.578681+00:00
-- url     : https://prove2.me/submissions/6626016d-a34b-45a6-b653-6967304b2a39

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem solution (g : GL (Fin n) E) (z : Fin n → E) :
    ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ ((g : Matrix (Fin n) (Fin n) E) *ᵥ z) = z := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
