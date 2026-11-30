-- Prove2me | solution 1 for PI.IntegralDiscriminantMembership.coords_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:42:22.216743+00:00
-- url     : https://prove2.me/submissions/9b6c9b51-0f61-493d-a4a3-f2f388674617

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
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
open ValuativeRel
open PI PI.IntegralDiscriminantMembership
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
namespace PI.IntegralDiscriminantMembership
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) {w : E} (hwn : w ∉ Set.range (algebraMap F E)) {a b a' b' : F}
    (h : algebraMap F E a + algebraMap F E b * w = algebraMap F E a' + algebraMap F E b' * w) :
    a = a' ∧ b = b' := by
  have h1 : algebraMap F E (b - b') * w = algebraMap F E (a' - a) := by
    rw [map_sub, map_sub, sub_mul]
    linear_combination h
  by_cases hb : b = b'
  · subst hb
    exact ⟨algebraMap_inj M (add_right_cancel h), rfl⟩
  · exfalso
    apply hwn
    refine ⟨(b - b')⁻¹ * (a' - a), ?_⟩
    rw [map_mul, ← h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hb), map_one, one_mul]
end PI.IntegralDiscriminantMembership
