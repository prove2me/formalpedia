-- Prove2me | solution 2 for Formalism.L2.Th1.F.SigmaConv.continuous_wFactor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:27.56848+00:00
-- url     : https://prove2.me/submissions/9c4619bf-8343-4f2b-8bfc-d084d56fbe18

import Definitions.hex_c8.hex_53.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Legendre
import Definitions.hex_1d.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_SigmaConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Filter
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.SigmaConv
theorem solution (l : ℂ) : Continuous (wFactor l) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold wFactor; first | fun_prop | continuity | measurability | simp_all | aesop)
