-- Prove2me | solution 1 for PI.NGStepBBW.qmul_memR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:24.318225+00:00
-- url     : https://prove2.me/submissions/a47024de-1e45-4464-96eb-f9979521437d

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Theorems.hex_41.hex_8e.Thm_PI_NGStepBBW_memR_of_split
import Theorems.hex_9f.hex_e5.Thm_PI_NGStepBBW_coords_mem_of_memO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace PI.NGStepBBW
theorem _root_.solution {M : Model F E} {g : SplitG M.L} (h : M.split = some g) {x : E} (hx : x ∈ M.L.O) :
    algebraMap F E (g.q : F) * x ∈ M.R := by
  obtain ⟨h1, h2⟩ := coords_mem_of_memO g hx
  apply memR_of_split h _ ⟨(g.e x).1, h1⟩ ⟨(g.e x).2, h2⟩
  rw [map_mul, AlgEquiv.commutes]
  ext
  · show (algebraMap F (F × F) (g.q : F) * g.e x).1 = (g.q : F) * (g.e x).1
    rw [Prod.fst_mul, Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  · show (algebraMap F (F × F) (g.q : F) * g.e x).2 = (g.q : F) * (g.e x).2
    rw [Prod.snd_mul, Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
end PI.NGStepBBW
