-- Prove2me | solution 2 for PIW.ClassFinD.diagGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:53:31.203788+00:00
-- url     : https://prove2.me/submissions/a4e25a93-5bd0-4976-ac72-67c1d8a75c0b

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
  rfl
