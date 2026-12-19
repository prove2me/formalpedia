-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.rmap_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:35:39.356594+00:00
-- url     : https://prove2.me/submissions/eaca55ef-8177-4e5e-8436-7235a57988c0

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_8c.hex_e3.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_fre_self
import Theorems.hex_82.hex_17.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_fre_ne
import Theorems.hex_e6.hex_0b.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_ext
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm AdelicGLn RestrictedTensor PiTensorProduct
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Mx : AdelicGKModule K n V} (D : AdelicDecomposition Mx)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (g : GL (Fin n) (v.adicCompletion K)) (y : D.finite.W v) :
    rmap D x hx v (D.finite.π v g y) =
      adelicTensorRep D.finite.π D.finite.ξ D.finite.mem_fixedVectors (localEmbedding v g) (rmap D x hx v y) := by
  apply Subtype.ext
  show PiTensorProduct.tprod ℂ (Function.update x v (D.finite.π v g y)) =
    tensorRep _ D.finite.π (toRestricted K n (localEmbedding v g)) (PiTensorProduct.tprod ℂ (Function.update x v y))
  rw [tensorRep_tprod]
  congr 1
  funext w
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self, Function.update_self]
    exact congrArg (fun b => D.finite.π _ b y) (fre_self w g).symm
  · rw [Function.update_of_ne hw, Function.update_of_ne hw]
    have e : (toRestricted K n (localEmbedding v g)) w = 1 := fre_ne v g hw
    rw [e, map_one]
    rfl
end GroundTheory.Automorphic.GJStandardLCuspidal
