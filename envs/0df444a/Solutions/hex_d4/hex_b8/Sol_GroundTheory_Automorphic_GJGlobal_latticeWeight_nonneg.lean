-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.latticeWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:45.333894+00:00
-- url     : https://prove2.me/submissions/f501a3e3-d06f-4709-8148-699dd9cbdd31

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_da.hex_08.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (M : ℕ)
    (ξ : Matrix (Fin n) (Fin n) K) : 0 ≤ latticeWeight J M ξ := by
  unfold latticeWeight
  split_ifs
  · exact inv_nonneg.2 (pow_nonneg (by linarith [infNorm_nonneg (ratMat ξ)]) _)
  · exact le_rfl
end GroundTheory.Automorphic.GJGlobal
