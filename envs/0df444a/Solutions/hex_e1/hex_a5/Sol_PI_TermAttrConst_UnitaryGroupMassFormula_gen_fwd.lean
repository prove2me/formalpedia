-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gen_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:29:18.542667+00:00
-- url     : https://prove2.me/submissions/19628b93-41fd-4dc0-afd9-e71bf8cb66d1

import Mathlib
import Definitions.hex_25.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GeneratorMemLocalLatticeBackward
import Definitions.hex_95.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_RelevanceConstantDoubleCosets
import Definitions.hex_bc.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
import Theorems.hex_8d.hex_04.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_UU_transport
import Theorems.hex_0d.hex_7f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_mplus
import Theorems.hex_2d.hex_86.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_BLat_transport
import Theorems.hex_33.hex_07.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_gmap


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
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {F : LFlag S r T} {x y : LFlag S r T'}
    (hFl : IsLift Λ F) (hFc : IsFixedConv Λ g F) (hxl : IsLift Λ x) (hxc : IsFixedConv Λ g x)
    (hyc : IsFixedConv Λ g y) (hya : IsAdmissible Λ g F y) (hxy : DCRel Λ F x y)
    (hgx : IsGeneric Λ g F x) : IsGeneric Λ g F y := by
  obtain ⟨ξ', hξ'⟩ := hya
  obtain ⟨n, hn, m, hm, hfr, hzt⟩ := hxy
  obtain ⟨ξ, hξ, hgx⟩ := hgx
  refine ⟨ξ', hξ', fun P => ?_⟩
  haveI := P.isPrime
  have hB := locP_BLat_transport hFl hxl hn hm hfr hzt P.asIdeal
  constructor
  · intro hP
    rw [hB, (hgx P).1 hP, ← locP_gmap]
    exact (gp_mplus P hFl hFc hxl hxc hyc hn hm hfr hξ hξ' hP).symm
  · intro hP
    rw [hB, (hgx P).2 hP, ← locP_gmap, UU_transport hFl hxl hn hm hfr hzt]
end PI.TermAttrConst.UnitaryGroupMassFormula
