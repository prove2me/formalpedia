-- Prove2me | solution 1 for BN.configVec_extend_embed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:02:25.939248+00:00
-- url     : https://prove2.me/submissions/d2da9825-6dc2-46e1-a276-f0e846f466aa

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_c8.hex_24.Thm_BN_configIdxEmbed_z0
import Theorems.hex_74.hex_c6.Thm_BN_configIdxEmbed_z
import Theorems.hex_b5.hex_17.Thm_BN_configIdxEmbed_y
import Theorems.hex_2f.hex_e4.Thm_BN_yVec_extend_castSucc
import Theorems.hex_82.hex_dc.Thm_BN_configIdx_cases
import Theorems.hex_72.hex_85.Thm_BN_configVec_y
import Theorems.hex_d6.hex_c5.Thm_BN_configVec_z
import Theorems.hex_50.hex_22.Thm_BN_configVec_z0


set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (ε xstar : ℝ)
    (α : ConfigIdx k p) :
    configVec s t (configExtendρ ρ ε) (configExtendx x xstar) (configIdxEmbed α) =
      configVec s t ρ x α := by
  refine configIdx_cases
    (P := fun β =>
      configVec s t (configExtendρ ρ ε) (configExtendx x xstar) (configIdxEmbed β) =
        configVec s t ρ x β) α ?_ ?_ ?_
  · rw [configIdxEmbed_z0, configVec_z0, configVec_z0]
  · intro i
    rw [configIdxEmbed_z, configVec_z, configVec_z]
  · intro j
    rw [configIdxEmbed_y, configVec_y, configVec_y, yVec_extend_castSucc]
end BN
