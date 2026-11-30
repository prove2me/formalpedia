-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.SD.shear_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:41:36.507578+00:00
-- url     : https://prove2.me/submissions/60748776-849c-4f9f-b7ad-c3e664f0b4af

import Mathlib
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_LocJacTyp
import Definitions.hex_4a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_Development
import Definitions.hex_70.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_BoxMulAlt
import Definitions.hex_40.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitAbs
import Definitions.hex_7b.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitSplit
import Definitions.hex_0b.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_BoxMul
import Definitions.hex_dc.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitShear
import Theorems.hex_6c.hex_5a.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_shear_first_coordinate
import Theorems.hex_9e.hex_e3.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_shear_second_coordinate
import Theorems.hex_ef.hex_b0.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_mem_box_iff
import Theorems.hex_a1.hex_c2.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_BM_locallyCompact_Fv
import Theorems.hex_1f.hex_d3.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_BM_secondCountable_Fv
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain PI.LocJacTyp
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv
attribute [local instance] Sd.finDim
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
open PI.UnitaryGroupMassFormula.LocJacTyp.SD
variable (D : SD σ v)
namespace PI.UnitaryGroupMassFormula.LocJacTyp.SD
theorem _root_.solution {ι : Type} (τ : ι → ι) : D.shear τ ⁻¹' Obox (E := E) v ι = Obox (E := E) v ι := by
  ext z
  rw [Set.mem_preimage, D.mem_box_iff, D.mem_box_iff]
  simp only [D.shear_first_coordinate, D.shear_second_coordinate]
  constructor
  · intro h k
    refine ⟨?_, (h k).2⟩
    have := sub_mem (h k).1 (h (τ k)).2
    simpa using this
  · intro h k
    exact ⟨add_mem (h k).1 (h (τ k)).2, (h k).2⟩
end PI.UnitaryGroupMassFormula.LocJacTyp.SD
