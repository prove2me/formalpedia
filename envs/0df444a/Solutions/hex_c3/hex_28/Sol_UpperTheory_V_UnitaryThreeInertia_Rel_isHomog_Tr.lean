-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.isHomog_Tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:37:05.498582+00:00
-- url     : https://prove2.me/submissions/b1d56574-5271-478c-9292-73eb2ab66c0f

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_a1.hex_61.Thm_UpperTheory_V_Alg_coeff_wcomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution {O σ : Type} [CommRing O] (a : Ideal O) (N : ℕ) (wt : σ → ℤ) : IsHomog O wt (Tr σ a N) := by
  intro f hf j n
  rw [coeff_wcomp]
  split_ifs
  · exact hf n
  · exact zero_mem _
end UpperTheory.V.UnitaryThreeInertia.Rel
