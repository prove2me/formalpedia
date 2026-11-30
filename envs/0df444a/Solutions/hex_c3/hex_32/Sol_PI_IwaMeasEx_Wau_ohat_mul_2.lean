-- Prove2me | solution 2 for PI.IwaMeasEx.Wau.ohat_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:01:48.550133+00:00
-- url     : https://prove2.me/submissions/95cd0460-1df3-4658-839b-500e14dd8e85

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]

theorem solution {a c : FiniteAdeleRing (𝓞 F) F} (ha : a ∈ Ohat F) (hc : c ∈ Ohat F) : a * c ∈ Ohat F := by
  intro v
  have : (a * c) v = a v * c v := rfl
  rw [this]
  exact mul_mem (ha v) (hc v)

