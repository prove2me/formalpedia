-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.fre_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:30:27.916287+00:00
-- url     : https://prove2.me/submissions/e61c4b64-0283-445d-9bc6-0c49e3a89aa1

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
open AutomorphicForm AdelicGLn GLnLocal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Classical
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (x : GL (Fin n) (v.adicCompletion K))
    (w : HeightOneSpectrum (𝓞 K)) :
    finiteRestrictedEquiv K n (localEmbedding v x) w =
      Pi.mulSingle (M := fun u : HeightOneSpectrum (𝓞 K) => GL (Fin n) (u.adicCompletion K)) v x w := by
  change finiteRestrictedEquiv K n ((finiteRestrictedEquiv K n).symm _) w = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl
end GroundTheory.Automorphic.GJStandardLCuspidal
