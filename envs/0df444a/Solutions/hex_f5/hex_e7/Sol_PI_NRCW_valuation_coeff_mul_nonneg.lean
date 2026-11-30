-- Prove2me | solution 1 for PI.NRCW.valuation_coeff_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:16:28.026366+00:00
-- url     : https://prove2.me/submissions/e1faa683-14ba-43e7-8ea6-2f4641d129c6

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Theorems.hex_8a.hex_46.Thm_PI_NRCW_mul_not_mem_P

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
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (P : HeightOneSpectrum (𝓞 D.host.E))
namespace PI.NRCW
theorem _root_.solution {x y : D.host.E} (hx : IntP P x) (hy : IntP P y) : IntP P (x * y) := by
  obtain ⟨s1, hs1, o1, h1⟩ := hx
  obtain ⟨s2, hs2, o2, h2⟩ := hy
  refine ⟨s1 * s2, mul_not_mem_P P hs1 hs2, o1 * o2, ?_⟩
  push_cast
  linear_combination ((s2 : D.host.E) * y) * h1 + (o1 : D.host.E) * h2
end PI.NRCW
