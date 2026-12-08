-- Prove2me | solution 3 for PIW.ClassFinD.diagGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:43.804608+00:00
-- url     : https://prove2.me/submissions/1570dcd3-efc1-43b8-a0cf-35c8dbf8931e

import Definitions.hex_b9.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_OhatCompact
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.ClassFinD
open NumberField IsDedekindDomain
theorem solution {R : Type} [CommRing R] (n : ℕ) (τ : Fin n → Rˣ) :
    (diagGL n τ).val = Matrix.diagonal fun i => (τ i : R) := by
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
