-- Prove2me | solution 1 for UpperTheory.PicD.Data.diff_mapDegZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:13.130633+00:00
-- url     : https://prove2.me/submissions/68b87510-b147-45e6-848a-3df26c0547fe

import Mathlib
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueBaseChangeEqOfMem
import Definitions.hex_78.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicData
import Theorems.hex_26.hex_13.Thm_UpperTheory_PicD_theta_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_56.hex_15.Thm_GlobalTheory_SymAlg_baseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.SymAlg.baseChangeEquiv_tmul


attribute [local simp] UpperTheory.PicD.theta_apply

set_option autoImplicit false
open CategoryTheory TensorProduct
noncomputable section
open UpperTheory UpperTheory.PicD
open UpperTheory.PicD.Data
variable (P : Data)
namespace UpperTheory.PicD.Data
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : P.S0.obj (CommRingCat.of R)) :
    P.dd S (P.r0 f x) = P.r1 f (P.dd R x) := by
  have := congrArg (fun φ => φ.hom x) (P.d.naturality (CommRingCat.ofHom f))
  simpa [dd, r0, r1] using this
end UpperTheory.PicD.Data
