-- Prove2me | solution 1 for GlobalTheory.FormalChartOf.mem_max_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:14.963836+00:00
-- url     : https://prove2.me/submissions/11c5668c-68c2-41d0-941a-66f283e22177

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_4b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFormalChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FormalChartOf
variable {R₀ : Type} [CommRing R₀]
namespace GlobalTheory.FormalChartOf
theorem _root_.solution {R K : LAlg R₀} (hK : maximalIdeal (K : Type) = ⊥) (ρ : LHom R K)
    (hρ : IsNilOver ρ) (a : (R : Type)) : a ∈ maximalIdeal (R : Type) ↔ a ∈ RingHom.ker ρ.1 := by
  constructor
  · intro ha
    have : ρ.1 a ∈ maximalIdeal (K : Type) := fun h => ha (ρ.2.map_nonunit a h)
    rw [hK] at this
    exact this
  · intro ha
    exact (hρ.2 a ha).not_isUnit
end GlobalTheory.FormalChartOf
