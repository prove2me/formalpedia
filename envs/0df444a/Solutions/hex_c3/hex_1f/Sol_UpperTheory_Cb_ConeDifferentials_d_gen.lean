-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.d_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:37.49823+00:00
-- url     : https://prove2.me/submissions/ce321db7-70d3-4ab3-a31d-0c353801e10e

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution (E : Spc) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (s : Sx E (n+1) T) :
    (((((chainsP R).obj E).d (n+1) n).app T).hom (gen E (n+1) T s)) =
      ∑ i : Fin (n+2), ((-1 : ℤ)^(i:ℕ)) • gen E n T (((E.δ i).app T) s) := by
  have hd : ((chainsP R).obj E).d (n+1) n =
      ∑ i : Fin (n+2), ((-1 : ℤ)^(i:ℕ)) • (freeP R).map (E.δ i) :=
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ n
  rw [hd, NatTrans.app_sum]
  erw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [NatTrans.app_zsmul]
  erw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  congr 1
  exact Finsupp.mapDomain_single
end UpperTheory.Cb.ConeDifferentials
