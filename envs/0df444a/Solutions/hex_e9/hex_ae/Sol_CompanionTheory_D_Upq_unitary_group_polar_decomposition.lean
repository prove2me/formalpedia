-- Prove2me | solution 1 for CompanionTheory.D.Upq.unitary_group_polar_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:12:27.671319+00:00
-- url     : https://prove2.me/submissions/82161def-93f5-4821-88b9-fb60eb446f33

import Mathlib
import Definitions.hex_5f.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_CoePolarExpHomeomorphComplexApply
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_e5.hex_da.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_PolarUH
import Theorems.hex_17.hex_59.Thm_CompanionTheory_D_Upq_polar_mem_UJ
import Theorems.hex_67.hex_e7.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_conjTranspose
import Theorems.hex_77.hex_41.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_mul_self
import Theorems.hex_0d.hex_86.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option linter.unusedSectionVars false
variable {m : Type*} [Fintype m] [DecidableEq m] {J : Matrix m m ℂ}
namespace CompanionTheory.D.Upq
theorem _root_.solution : PI.QuotSetU.UnitaryGroupMassFormula.PolarUH := by
  intro k r g hg
  have hHh := PI.QuotSetU.UnitaryGroupMassFormula.hpk_conjTranspose k r
  have hHH := PI.QuotSetU.UnitaryGroupMassFormula.hpk_mul_self k r
  have hU : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).2 (PI.QuotSetU.UnitaryGroupMassFormula.uh_det hg)
  set G : GL (Fin (2 * r + k + 1)) ℂ := hU.unit with hGdef
  have hGg : (G : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) = g := hU.unit_spec
  have hgG : (G : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)ᴴ *
      PI.QuotSetU.Hpk k r * G = PI.QuotSetU.Hpk k r := by rw [hGg]; exact hg
  obtain ⟨hp, hu⟩ := polar_mem_UJ hHH hHh G hgG
  refine ⟨polarUnitary G, polarPos G, hu, ?_, hp, (polarPos_posDef G).isHermitian, ?_⟩
  · have := mem_unitaryGroup_iff'.1 (polarUnitary_mem G)
    rwa [star_eq_conjTranspose] at this
  · rw [polarUnitary_mul_polarPos, hGg]
end CompanionTheory.D.Upq
