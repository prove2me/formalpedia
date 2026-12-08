-- Prove2me | solution 3 for PI.IwaMeasEx.Gauge.ZetaZeros.uMat_powA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:24.391053+00:00
-- url     : https://prove2.me/submissions/9d8b569c-4ca2-4733-87d6-659f7662b733

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
theorem solution {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) (k : ℕ) : uMat (g ^ k) = uMat g ^ k := by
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
  | (try unfold uMat; first | rfl | omega | ring | norm_num | simp_all | grind)
