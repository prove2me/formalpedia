-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.coe_zInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:42.234709+00:00
-- url     : https://prove2.me/submissions/20ced3e8-1233-46dd-9d80-93fd2a2a9df0

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Theorems.hex_8d.hex_08.Thm_GroundTheory_Automorphic_UnitaryAdmissible_ringEquiv_posIdele
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (s : {r : ℝ // 0 < r}) :
    (((zInf K n s : archGroup K n) : (ArchMatrix K n)ˣ) : ArchMatrix K n) =
      algebraMap ℝ (ArchMatrix K n) ((s : ℝ) ^ centralExp K n) := by
  refine Matrix.ext fun a b => ?_
  change InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((((centralSection K n s : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) a b).1) = _
  rw [centralSection, MonoidHom.comp_apply, MonoidHom.comp_apply, scalarUnits_apply, coe_diagUnits]
  change _ = (Matrix.diagonal fun _ => algebraMap ℝ (mixedEmbedding.mixedSpace K)
    ((s : ℝ) ^ centralExp K n) : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) a b
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, posIdeleHom_apply]
    exact ringEquiv_posIdele _ _
  · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab]
    exact map_zero _
end GroundTheory.Automorphic.UnitaryAdmissible
