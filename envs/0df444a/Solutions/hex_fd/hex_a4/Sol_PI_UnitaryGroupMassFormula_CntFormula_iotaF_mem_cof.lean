-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.iotaF_mem_cof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:39:04.812882+00:00
-- url     : https://prove2.me/submissions/fc5989fd-602d-4e25-b97e-8a89f46e9028

import Mathlib
import Definitions.hex_f4.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDiff
import Definitions.hex_5f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodREp
import Theorems.hex_a6.hex_92.Thm_PI_UnitaryGroupMassFormula_CntFormula_memO_iff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (D : Formalism.BasicNotions.D7) (x : D.host.F) :
    ∀ᶠ p in Filter.cofinite, (D.s.atP p).ιF x ∈ 𝒪[(D.s.atP p).Fp] := by
  have hfin := IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 D.host.F) x
  refine hfin.eventually_cofinite_notMem.mono fun p hp => ?_
  rw [memO_iff, ← map_one (D.s.atP p).ιF, (D.s.atP p).val, map_one]
  exact not_lt.mp hp
end PI.UnitaryGroupMassFormula.CntFormula
