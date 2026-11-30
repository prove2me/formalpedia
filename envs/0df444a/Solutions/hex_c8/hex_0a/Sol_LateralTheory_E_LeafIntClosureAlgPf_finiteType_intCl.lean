-- Prove2me | solution 1 for LateralTheory.E.LeafIntClosureAlgPf.finiteType_intCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:28.533458+00:00
-- url     : https://prove2.me/submissions/ba4ab656-0218-4285-885a-344fedf2f984

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_a1.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LeafIntClosureAlgPf
open LateralTheory.E.LeafNormalModelPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L]
namespace LateralTheory.E.LeafIntClosureAlgPf
theorem _root_.solution (u : L) (h : Module.Finite (Algebra.adjoin Ω {u}) (integralClosure (Algebra.adjoin Ω {u}) L)) :
    Algebra.FiniteType Ω (intCl Ω u) := by
  have h1 : Algebra.FiniteType Ω (Algebra.adjoin Ω {u}) :=
    (Subalgebra.fg_iff_finiteType _).1 ⟨{u}, by rw [Finset.coe_singleton]⟩
  have h2 : Algebra.FiniteType (Algebra.adjoin Ω {u}) (integralClosure (Algebra.adjoin Ω {u}) L) := inferInstance
  have h3 : Algebra.FiniteType Ω (integralClosure (Algebra.adjoin Ω {u}) L) :=
    Algebra.FiniteType.trans (S := Algebra.adjoin Ω {u}) h1 h2
  exact h3
end LateralTheory.E.LeafIntClosureAlgPf
