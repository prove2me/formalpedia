-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Link.nineFree_of_use
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:08:17.36709+00:00
-- url     : https://prove2.me/submissions/1606ea0b-9b92-48a2-ba3d-82e28f3b8874

import Mathlib
import Definitions.hex_8c.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_HsLinksOfUse
import Definitions.hex_b6.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_GrassmannianHeightBoundOfSystems
import Definitions.hex_7b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NineFreeOfIntersection
import Definitions.hex_4d.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_NineFreeOfUse
import Theorems.hex_37.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_grassmannian_height_bound_of_systems
import Theorems.hex_d4.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Giv_hsLinks_of_use
import Theorems.hex_b0.hex_0f.Thm_GlobalTheory_T_push_down_of_arith_intersection_system


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Link
namespace GlobalTheory.CompanionTheory.Ar.Link
theorem _root_.solution :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → Prov.ZhangDimensionPushDownGrassmannianHeightBounds := by
  intro hI hU hBig hRes
  obtain ⟨-, -, -, -, hZ, hD⟩ := GlobalTheory.CompanionTheory.Ar.Giv.hsLinks_of_use hU hBig
  exact ⟨hZ, hD, trivial, GlobalTheory.T.push_down_of_arith_intersection_system hI, GlobalTheory.CompanionTheory.Ar.Giv.grassmannian_height_bound_of_systems hI hU hBig hRes⟩
end GlobalTheory.CompanionTheory.Ar.Link
