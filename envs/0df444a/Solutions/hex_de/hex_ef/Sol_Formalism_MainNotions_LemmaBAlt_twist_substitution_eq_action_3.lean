-- Prove2me | solution 3 for Formalism.MainNotions.LemmaBAlt.twist_substitution_eq_action
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:38:30.227478+00:00
-- url     : https://prove2.me/submissions/aa4f42d3-9fb3-4bb0-b416-1dd5908a7b1d

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' B B' : Type*} [CommRing R] [CommRing R'] [CommRing B] [CommRing B'] {ι : Type*} {n : ℕ}
  (LL : Letters ι) (S : Set ι)
theorem solution (j : Fin n) :
    twistSub (R := R) LL S j = twistedMatrixSubstitution LL S (coefL R n) (twistMat R n j 1) (twistMat R n j (-1)) := by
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
  | (try unfold twistedMatrixSubstitution; try unfold coefL; try unfold twistMat; first | rfl | omega | ring | norm_num | simp_all | grind)
