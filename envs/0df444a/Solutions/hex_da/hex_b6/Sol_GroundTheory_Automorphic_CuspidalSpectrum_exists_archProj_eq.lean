-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_archProj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:14.420833+00:00
-- url     : https://prove2.me/submissions/0b863dda-3d4f-4f6b-aef7-2187de724c19

import Mathlib
import Definitions.hex_ba.hex_e5.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_RconvDiff
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Theorems.hex_d2.hex_d0.Thm_GroundTheory_Automorphic_AutomorphicForm_infEmb_mul_finEmb
import Theorems.hex_37.hex_e2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archProj_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {g : normOneGL K n} (hg : (AdelicGLn.prodEquiv K n g).2 = 1) :
    ∃ C : ArchUnits K n, archProj K n C = g ∧
      (C : ArchMatrix K n) = archMat K n ((g : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) := by
  set h := (AdelicGLn.prodEquiv K n g).1
  set C : ArchUnits K n := ((archEquiv K n h : archGroup K n) : ArchUnits K n)
  have hincl : archIncl K n C = g := by
    have h1 := infEmb_mul_finEmb (K := K) (n := n) g
    rw [hg, map_one, mul_one] at h1
    exact h1
  refine ⟨C, ?_, ?_⟩
  · rw [archProj_of_mem (hincl ▸ g.2)]
    exact Subtype.ext hincl
  · rfl
end GroundTheory.Automorphic.CuspidalSpectrum
