-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.one_le_v_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:13:45.954232+00:00
-- url     : https://prove2.me/submissions/2428c3f0-a306-4570-b1ba-76d4b3dec215

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {a : 𝒪} : 1 ≤ v a ↔ π ∣ a := by
  rw [← addVal_uniformizer hπ, addVal_le_iff_dvd]
end GroundTheory.Arith.Abelian
