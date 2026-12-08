-- Prove2me | solution 3 for Formalism.L2.Th1.F.Cm1.sqrt_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:46:13.786591+00:00
-- url     : https://prove2.me/submissions/6b2fe553-2dde-481e-883b-028246c5e588

import Definitions.hex_d9.hex_7f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_CMQuasiPeriodConst
import Definitions.hex_35.hex_c5.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_CmAlternatingForm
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.Cm1
theorem solution (d : ℕ) : Real.sqrt d * Real.sqrt d = d := by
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
  | (try unfold Real.sqrt; first | rfl | simp_all | ring | omega | grind | aesop)
