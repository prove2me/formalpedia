-- Prove2me | solution 1 for PI.VolStabS.InvariantStabilizerAssembly.invStab_of_finVol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:52:59.007634+00:00
-- url     : https://prove2.me/submissions/512e4bef-7d06-4bff-9a81-82d1225d9eda

import Mathlib
import Definitions.hex_6b.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeSt
import Definitions.hex_70.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnimodStab
import Definitions.hex_c5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExFDStabFin
import Definitions.hex_8e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InvariantStabilizerAssembly
import Theorems.hex_69.hex_87.Thm_PI_VolStabS_exFDStab_holds
import Theorems.hex_b1.hex_a9.Thm_PI_VolStabS_um_countable_HFinIn
import Theorems.hex_91.hex_5c.Thm_PI_VolStabS_um_rightInv
import Theorems.hex_b0.hex_d3.Thm_PI_VolStabS_um_sigmaCompact
import Theorems.hex_ac.hex_d7.Thm_PI_VolStabS_us_invInv
import Theorems.hex_ee.hex_30.Thm_PI_VolStabS_us_isClosed_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.InvariantStabilizerAssembly
open PI.VolStabS MeasureTheory Measure Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField PI.VolFromSW
open scoped TensorProduct
namespace PI.VolStabS.InvariantStabilizerAssembly
theorem _root_.solution (hFV : FinVolStab) : InvStab := by
  intro F E _ _ _ _ _ σ hσ M J hJ hSWa1 hSWc1 a ha1 ha2 X0 hT hdet μ'' hμ''
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hσ.2.2.1]; norm_num)
  have hcl := us_isClosed_stab F E σ M a J X0
  have : LocallyCompactSpace (stabT (AF F) σ J X0) :=
    hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : Countable (HFinIn (AF F) σ J) := um_countable_HFinIn F E σ M J
  let f : ratIn F E σ M J (stabT (AF F) σ J X0) → HFinIn (AF F) σ J := fun x =>
    ⟨((x : stabT (AF F) σ J X0) : HA (AF F) σ J),
      (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 x.2)).1⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have e := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext e)
  have : Countable (ratIn F E σ M J (stabT (AF F) σ J X0)) := hinj.countable
  obtain ⟨𝓕, h𝓕⟩ :=
    exFDStab_holds F E σ hσ M J hJ hSWa1 hSWc1 a ha1 ha2 X0 hT hdet μ'' hμ''
  have hfin := hFV F E σ hσ M J hJ hSWa1 hSWc1 a ha1 ha2 X0 hT hdet μ'' hμ'' 𝓕 h𝓕
  have : SigmaCompactSpace (stabT (AF F) σ J X0) :=
    um_sigmaCompact (ratIn F E σ M J (stabT (AF F) σ J X0)) μ'' 𝓕 h𝓕 hfin
  have : IsMulRightInvariant μ'' :=
    um_rightInv (ratIn F E σ M J (stabT (AF F) σ J X0)) μ'' 𝓕 h𝓕 hfin
  exact us_invInv μ''
end PI.VolStabS.InvariantStabilizerAssembly
