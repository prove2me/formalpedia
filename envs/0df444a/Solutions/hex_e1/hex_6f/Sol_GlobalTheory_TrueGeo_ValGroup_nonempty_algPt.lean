-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ValGroup.nonempty_algPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:59:34.341134+00:00
-- url     : https://prove2.me/submissions/112434f8-7df5-424a-8ccb-7f53d2b34066

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_f3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLog
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ValGroup
namespace GlobalTheory.TrueGeo.ValGroup
theorem _root_.solution {F : Type} [Field F] [NumberField F] (Y : Var F) : Nonempty (AlgPt Y) := by
  have hP : IsProper Y.str := by
    have := isProper_str F Y.N
    change IsProper (Y.I.subschemeι ≫ PSpace.str F Y.N)
    infer_instance
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.str
  obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton (X := Y.X) Set.univ_nonempty
  obtain ⟨⟨y, -⟩⟩ := ((ExtConj.main F).2.1 Y x hx).1
  exact ⟨y⟩
end GlobalTheory.TrueGeo.ValGroup
