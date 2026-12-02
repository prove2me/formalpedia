-- Prove2me | solution 1 for GroundTheory.Automorphic.isCongr_of_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:18:27.876822+00:00
-- url     : https://prove2.me/submissions/ee2edd52-e09c-49ca-8d17-76f9ed191b7d

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Theorems.hex_f2.hex_92.Thm_GroundTheory_Automorphic_det_map_ringEquiv
import Theorems.hex_80.hex_c3.Thm_GroundTheory_Automorphic_isCongr_map_iff
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_3f.hex_0c.Thm_GroundTheory_Automorphic_isCongr_one_of_split
import Theorems.hex_ca.hex_9b.Thm_GroundTheory_Automorphic_sqSplitEquiv_star
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open Module Matrix
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (h2 : (2 : F) ≠ 0) {d r : F} (hr : r ≠ 0) (hd : r ^ 2 = d)
    {H H' : Matrix ι ι (QuadraticAlgebra F d 0)}
    (hH : IsHermitianFor (conjHom F (QuadraticAlgebra F d 0)) H)
    (hH' : IsHermitianFor (conjHom F (QuadraticAlgebra F d 0)) H')
    (hu : IsUnit H.det) (hu' : IsUnit H'.det) :
    IsCongr (conjHom F (QuadraticAlgebra F d 0)) H H' := by
  set e := sqSplitEquiv h2 hr hd
  have he := sqSplitEquiv_star h2 hr hd
  rw [← isCongr_map_iff e he]
  have k1 := isCongr_one_of_split (H.map e) (hH.map (e : _ →+* F × F) he)
    (by rw [det_map_ringEquiv]; exact hu.map e)
  have k2 := isCongr_one_of_split (H'.map e) (hH'.map (e : _ →+* F × F) he)
    (by rw [det_map_ringEquiv]; exact hu'.map e)
  exact k1.trans k2.symm
end GroundTheory.Automorphic
