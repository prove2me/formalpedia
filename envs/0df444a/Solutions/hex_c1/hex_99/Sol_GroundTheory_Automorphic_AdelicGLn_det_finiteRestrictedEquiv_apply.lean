-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.det_finiteRestrictedEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:20:43.773411+00:00
-- url     : https://prove2.me/submissions/f5b903a1-3638-4885-bccc-ff2bd6f71131

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution (g : FiniteAdelicGL K n) (v : HeightOneSpectrum (𝓞 K)) :
    (Matrix.GeneralLinearGroup.det (finiteRestrictedEquiv K n g v : GL (Fin n) (v.adicCompletion K)) :
      v.adicCompletion K) = (Matrix.GeneralLinearGroup.det g : FiniteAdeleRing (𝓞 K) K) v := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply]
  change _ = evalFinite v _
  rw [RingHom.map_det]
  rfl
end GroundTheory.Automorphic.AdelicGLn
