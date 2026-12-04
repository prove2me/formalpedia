-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.twistedWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:48.689113+00:00
-- url     : https://prove2.me/submissions/42f4a7ae-cf72-46fc-825d-899baf2e2579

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
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (M : ℕ)
    (x y : AdelicGLn.AdelicGL K n) (ξ : Matrix (Fin n) (Fin n) K) : 0 ≤ twistedWeight I M x y ξ := by
  unfold twistedWeight
  refine mul_nonneg (inv_nonneg.2 (pow_nonneg ?_ _)) (by split_ifs <;> norm_num)
  linarith [infNorm_nonneg (((x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) *
    ratMat ξ * (y : Matrix (Fin n) (Fin n) 𝔸[K]))]
end GroundTheory.Automorphic.GJGlobal
