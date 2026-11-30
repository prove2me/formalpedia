-- Prove2me | solution 1 for P2M_GlobalTheory_DualIndex_dual_relIndex_dvd__157a9fe58fe9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:53:02.758337+00:00
-- url     : https://prove2.me/submissions/c8f44704-7db7-48de-ac29-6e2541067e7e

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGramDetEqIndex
import Theorems.hex_1d.hex_e7.Thm_GlobalTheory_DualIndex_dual_relIndex_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.DualIndex
variable {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (B : LinearMap.BilinForm F V)
namespace GlobalTheory.DualIndex
theorem _root_.solution {M L : Submodule (𝓞 F) V} (h : M ≤ L) (hL : L.FG) :
    (B.dualSubmodule L).toAddSubgroup.relIndex (B.dualSubmodule M).toAddSubgroup ∣
    M.toAddSubgroup.relIndex L.toAddSubgroup := by
  obtain ⟨s, hs⟩ := hL
  have := dual_relIndex_dvd B M s
  rwa [hs, sup_eq_right.2 h] at this
end GlobalTheory.DualIndex
