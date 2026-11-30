-- Prove2me | solution 1 for Formalism.L2.G.isUnit_det_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:14.219158+00:00
-- url     : https://prove2.me/submissions/808a632b-fd9f-4948-a7f9-3d4bc020faa7

import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix MvPolynomial
open scoped TensorProduct
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {Tau : Type} [Fintype Tau] {n : ℕ}
namespace Formalism.L2.G
theorem _root_.solution (z : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) (hz : IsUnit z.det) :
    IsUnit ((z.submatrix id Fin.rev)ᵀ).det := by
  have h1 : (z.submatrix id Fin.rev).det = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (P.m + 1))) * z.det :=
    Matrix.det_permute' Fin.revPerm z
  rw [Matrix.det_transpose, h1]
  refine IsUnit.mul ?_ hz
  exact (Units.isUnit (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (P.m + 1))))).map (Int.castRingHom ℂ)
end Formalism.L2.G
