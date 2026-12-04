-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:29:39.213588+00:00
-- url     : https://prove2.me/submissions/679370df-3992-4cf5-8b8d-bc706967a440

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
variable {k : Type} [Field k] {T : Scheme.{0}} [Algebra k Γ(T, ⊤)] {E F : T.Modules} {r : ℕ}
variable [IsIntegral T]
namespace GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
theorem _root_.solution (h : IsVB E r) : degCh2 k E =
    ((chi k E : ℚ) + chi k (dual E)) / 2 - r * (chi k (structureModule T) : ℚ) := by
  rw [degCh2, h.genRank_eq]
end GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
