-- Prove2me | solution 3 for PI.ScalarPairDr.W.zhat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:04.398437+00:00
-- url     : https://prove2.me/submissions/02e9dca7-0d1c-449e-8709-a3dcac664e40

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : E}
theorem solution (F : FlagG S r T) (F' : FlagG S r T') (i j : Fin (r + 1)) :
    Zhat F F' i j = S.hT (F.fvec i) (F'.fvec j) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Zhat; try unfold S.hT; try unfold F.fvec; first | rfl | simp_all | ring | omega | grind | aesop)
