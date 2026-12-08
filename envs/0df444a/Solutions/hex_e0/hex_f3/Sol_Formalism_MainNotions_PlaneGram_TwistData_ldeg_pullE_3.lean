-- Prove2me | solution 3 for Formalism.MainNotions.PlaneGram.TwistData.ldeg_pullE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:25.222599+00:00
-- url     : https://prove2.me/submissions/fbde4966-7bd5-4eb2-937a-a3fe9051e61f

import Definitions.hex_4e.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SubstitutionXFirstEmbedding
import Definitions.hex_ca.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MonomialMemPolKSg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.TwistData
variable {K : Type} [Field K] (D : TwistData K) (j : Fin D.J)
theorem solution (ζ : D.EM) (k : Fin (D.nB j + D.r)) :
    ldeg (D.pullE j ζ) k = ldeg ζ (D.e0 j k) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ldeg; try unfold D.pullE; try unfold D.e0; first | rfl | omega | ring | norm_num | simp_all | grind)
