-- Prove2me | solution 1 for Nikodym.LowerBound.inf_homogeneousSubmodule_inf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:50:45.111211+00:00
-- url     : https://prove2.me/submissions/9d928bff-1397-40db-8019-dabf026b45b7

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A B : Ideal (MvPolynomial σ K)}
namespace Nikodym.LowerBound
theorem _root_.solution (A B : Ideal (MvPolynomial σ K)) (t : ℕ) :
    (A ⊓ B).restrictScalars K ⊓ homogeneousSubmodule σ K t =
      (A.restrictScalars K ⊓ homogeneousSubmodule σ K t) ⊓
        (B.restrictScalars K ⊓ homogeneousSubmodule σ K t) := by
  ext x
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem]
  tauto
end Nikodym.LowerBound
