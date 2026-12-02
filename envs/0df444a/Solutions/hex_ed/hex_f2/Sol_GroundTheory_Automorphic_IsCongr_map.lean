-- Prove2me | solution 1 for GroundTheory.Automorphic.IsCongr.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:59:24.753343+00:00
-- url     : https://prove2.me/submissions/bb23547b-d3cc-4809-82ab-e796e068dcb5

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct
variable {A : Type*} [CommRing A] (s : A →+* A) {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {s}
namespace GroundTheory.Automorphic
namespace IsCongr
theorem _root_.solution {B : Type*} [CommRing B] {t : B →+* B} (φ : A →+* B)
    (hφ : ∀ x, φ (s x) = t (φ x)) {H H' : Matrix ι ι A} (h : IsCongr s H H') :
    IsCongr t (H.map φ) (H'.map φ) := by
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨P.map φ, ?_, (map_unitaryExpr φ hφ H P).symm⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact hP.map φ
end IsCongr
end GroundTheory.Automorphic
