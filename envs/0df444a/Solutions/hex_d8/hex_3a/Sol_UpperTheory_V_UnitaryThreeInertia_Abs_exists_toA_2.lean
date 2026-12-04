-- Prove2me | solution 2 for UpperTheory.V.UnitaryThreeInertia.Abs.exists_toA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:49:02.310249+00:00
-- url     : https://prove2.me/submissions/cc93662a-dd0a-46c0-bc94-a1819a3ec0ce

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Theorems.hex_83.hex_42.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_mkF_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Abs
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (W : WPres O ℤ R)
namespace UpperTheory.V.UnitaryThreeInertia.Abs
theorem _root_.solution {j : ℤ} {y : R} (hy : y ∈ W.part j) : ∃ f ∈ Fgr O W.wt j, toA W f = ⟨y, W.part_le_A hy⟩ := by
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨mkF g hg, mkF_mem g hg, rfl⟩
end UpperTheory.V.UnitaryThreeInertia.Abs
