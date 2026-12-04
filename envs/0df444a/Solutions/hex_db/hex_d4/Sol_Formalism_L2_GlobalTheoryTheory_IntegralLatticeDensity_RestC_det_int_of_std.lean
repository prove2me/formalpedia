-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.det_int_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:22:32.973668+00:00
-- url     : https://prove2.me/submissions/05a3de78-4dbd-46db-a0c5-c5fc866c363d

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Theorems.hex_96.hex_e5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_entry_mem_of_std
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
theorem _root_.solution {N : ℕ} {M : Matrix (Fin N) (Fin N) D.host.E}
    (hM : ∀ v ∈ Formalism.MainNotions.StandardLatticesGL3.stdL D N, M.mulVec v ∈ Formalism.MainNotions.StandardLatticesGL3.stdL D N) : M.det ∈ (1 : IdE D) := by
  have h := fun i j => Submodule.mem_one.mp (entry_mem_of_std hM i j)
  choose A hA using h
  have hMA : M = (algebraMap (𝓞 D.host.E) D.host.E).mapMatrix A := by
    ext i j
    exact (hA i j).symm
  rw [hMA]
  exact Submodule.mem_one.mpr ⟨Matrix.det (A : Matrix (Fin N) (Fin N) (𝓞 D.host.E)), RingHom.map_det _ (A : Matrix (Fin N) (Fin N) (𝓞 D.host.E))⟩
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
