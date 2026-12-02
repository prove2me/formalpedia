-- Prove2me | solution 1 for LateralTheory.E.ULAStalkPf.polyPO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:42:46.458605+00:00
-- url     : https://prove2.me/submissions/56918bb9-359e-4f92-9d9d-8ddb77784796

import Definitions.hex_b6.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks
import Definitions.hex_ef.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks_PolyPO
import Theorems.hex_9b.hex_08.Thm_LateralTheory_E_t_E3Cut_Good_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.ULAStalkPf
namespace LateralTheory.E.ULAStalkPf
theorem _root_.solution : PolyPO := by
  intro A B b
  let _ : Algebra A B := b.hom.toAlgebra
  let _ : Algebra (Polynomial A) (Polynomial B) := (Polynomial.mapRingHom b.hom).toAlgebra
  have _ : IsScalarTower A (Polynomial A) (Polynomial B) := IsScalarTower.of_algebraMap_eq (fun a => by
    change Polynomial.C (b.hom a) = Polynomial.map b.hom (Polynomial.C a)
    rw [Polynomial.map_C])
  have hP : Algebra.IsPushout A B (Polynomial A) (Polynomial B) := by
    refine ⟨IsBaseChange.of_equiv (polyEquivTensor' A B).symm.toLinearEquiv (fun p => ?_)⟩
    change (polyEquivTensor A B).symm (1 ⊗ₜ p) = Polynomial.map b.hom p
    rw [polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]; rfl
  exact CommRingCat.isPushout_iff_isPushout.mpr hP.symm
end LateralTheory.E.ULAStalkPf
