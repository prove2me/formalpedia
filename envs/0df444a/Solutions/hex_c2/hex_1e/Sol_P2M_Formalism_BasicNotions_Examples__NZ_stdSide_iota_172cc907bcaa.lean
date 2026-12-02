-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_stdSide_iota_172cc907bcaa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:36:29.121435+00:00
-- url     : https://prove2.me/submissions/a4a1197e-bd3b-4603-abc4-8745c9d19caa

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Theorems.hex_d5.hex_ca.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdSide_downTo_963cb7f2d046

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7) (c : CentralCharacterOne D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) : (stdSide D c b).iota μ = LinearMap.id := by
  show (LinearMap.id : EE →ₗ[ℂ] EE) ∘ₗ (stdSide D c b).downTo μ D.R.m ∘ₗ (LinearMap.id : EE →ₗ[ℂ] EE) = _
  rw [stdSide_downTo]; rfl
end Formalism.BasicNotions.Examples₂.NZ
