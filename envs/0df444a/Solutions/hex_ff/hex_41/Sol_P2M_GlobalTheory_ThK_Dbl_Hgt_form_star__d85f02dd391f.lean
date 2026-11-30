-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_Dbl_Hgt_form_star__d85f02dd391f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T01:27:33.266037+00:00
-- url     : https://prove2.me/submissions/8415abf9-fb42-4bfe-ba87-0277330337d0

import Mathlib
import Definitions.hex_e9.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasIwasawaOfFrame
import Definitions.hex_13.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
import Theorems.hex_55.hex_0c.Thm_GlobalTheory_CompanionTheory_WittOrbit_map_map_eq
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_77.hex_c9.Thm_P2M_GlobalTheory_CompanionTheory_WittOrbit_map_mul__1fe27c0cd3d2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.CompanionTheory.IwaDbl.FrameCore GlobalTheory.CompanionTheory.WittOrbit GlobalTheory.WeilM Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
variable {S : Type} [CommRing S] {c : S →ₐ[ℤ] S} {A : Subring S} {ε : S}
namespace GlobalTheory.ThK.Dbl.Hgt
theorem _root_.solution {l m n : Type} [Fintype m] (hc : ∀ z, c (c z) = z) {H : Matrix m m S} (hH : (H.map c)ᵀ = ε • H)
    (X : Matrix m l S) (Y : Matrix m n S) : ((Xᵀ * H * Y.map c).map c)ᵀ = ε • (Yᵀ * H * X.map c) := by
  rw [map_mul', map_mul', map_map_eq hc, transpose_mul, transpose_mul, hH, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  rfl
end GlobalTheory.ThK.Dbl.Hgt
