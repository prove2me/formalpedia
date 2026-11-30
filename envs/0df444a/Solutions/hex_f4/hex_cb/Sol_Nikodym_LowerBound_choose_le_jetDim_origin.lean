-- Prove2me | solution 1 for Nikodym.LowerBound.choose_le_jetDim_origin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:06:20.930174+00:00
-- url     : https://prove2.me/submissions/337b2ec6-a2db-46c3-a9b4-205803451445

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Theorems.hex_72.hex_bd.Thm_Nikodym_LowerBound_choose_le_jetDim_origin_of_injective
import Theorems.hex_c7.hex_ae.Thm_Nikodym_LowerBound_choose_add_le_choose_add
import Theorems.hex_4f.hex_6d.Thm_Nikodym_LowerBound_exists_linear_normalization
import Theorems.hex_28.hex_ab.Thm_Nikodym_LowerBound_quotDim_le_of_pow_idealOfVars_le_tangentIdeal_sup
import Theorems.hex_2e.hex_4e.Thm_Nikodym_LowerBound_tangentIdeal_isHomogeneous
import Theorems.hex_05.hex_7f.Thm_Nikodym_LowerBound_tangentIdeal_ne_top


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hI : I ≤ idealOfVars (Fin d) K) {r : ℕ} (hr : 1 ≤ r) :
    (r + quotDim I - 1).choose (quotDim I) ≤ jetDim I 0 r := by
  obtain ⟨y, hy, hinj, N, hN⟩ := exists_linear_normalization (tangentIdeal I)
    (tangentIdeal_ne_top hI) (tangentIdeal_isHomogeneous I)
  have hk : quotDim I ≤ quotDim (tangentIdeal I) :=
    quotDim_le_of_pow_idealOfVars_le_tangentIdeal_sup I hI hy hN
  calc (r + quotDim I - 1).choose (quotDim I)
      = (r - 1 + quotDim I).choose (quotDim I) := by congr 1; omega
    _ ≤ (r - 1 + quotDim (tangentIdeal I)).choose (quotDim (tangentIdeal I)) :=
        choose_add_le_choose_add (r - 1) hk
    _ ≤ jetDim I 0 r := choose_le_jetDim_origin_of_injective I hy hinj hr
end Nikodym.LowerBound
