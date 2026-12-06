-- Prove2me | solution 2 for GlobalTheory.RegSch.StdPos.map_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:47.613692+00:00
-- url     : https://prove2.me/submissions/8b7d8b1f-b81e-40f3-9ed1-1cb33aad0b5d

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_RegSch_StdPos_map_cT
import Theorems.hex_0b.hex_5b.Thm_GlobalTheory_RegSch_StdPos_map_form
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.StdPos
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {R : Type} [CommRing R] (s : R →+* R) {n r m : ℕ} (J : Matrix (Fin n) (Fin n) R)
namespace GlobalTheory.RegSch.StdPos
theorem _root_.solution {A : Type} [CommRing A] {s' : A →+* A} {φ : A →+* R} (h : ∀ x, φ (s' x) = s (φ x)) (c : GL (Fin m) A)
    (P P' : Matrix (Fin r) (Fin n) A) (Q : Matrix (Fin m) (Fin n) A) :
    (cT s' P * P + cT s' Q * ((cT s' (c⁻¹).1 * (c⁻¹).1) * Q) + cT s' P' * P').map φ =
      cT s (P.map φ) * P.map φ + cT s (Q.map φ) * ((cT s ((bc φ c)⁻¹).1 * ((bc φ c)⁻¹).1) * Q.map φ) +
        cT s (P'.map φ) * P'.map φ := by
  rw [← map_form s h, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), Matrix.map_mul (M := P),
    Matrix.map_mul (M := P'), Matrix.map_mul (L := cT s' Q), Matrix.map_mul (M := Q), map_cT s h, map_cT s h, map_cT s h]
end GlobalTheory.RegSch.StdPos
