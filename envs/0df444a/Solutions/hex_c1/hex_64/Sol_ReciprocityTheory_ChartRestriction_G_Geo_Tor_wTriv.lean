-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.wTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:02:50.215096+00:00
-- url     : https://prove2.me/submissions/d74d1c04-6d87-4264-9a81-a7c88f61a681

import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Theorems.hex_e2.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_unique_of_rig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : Out.GlobalFnsSt) : WTrivSt := by
  intro E _ _ _ H D l c k _ bF a P _ oP φ he w₁ w₂ e h₁ h₂
  obtain ⟨-, g₁, m₁, -⟩ := h₁
  obtain ⟨-, g₂, m₂, -⟩ := h₂
  exact iso_unique_of_rig hG P.toPre.P.A P.toPre.P.isAb P.toPre.P.isLB a.D₀.P.isLB g₁ g₂ m₁ m₂
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
