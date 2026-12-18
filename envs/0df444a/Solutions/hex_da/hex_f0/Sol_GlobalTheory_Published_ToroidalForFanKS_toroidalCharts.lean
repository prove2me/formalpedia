-- Prove2me | solution 1 for GlobalTheory.Published.ToroidalForFanKS.toroidalCharts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:07:15.102497+00:00
-- url     : https://prove2.me/submissions/2d103143-0814-4979-a2f5-f438c768ddfe

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_8e.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotHasChartOfOfMinEqZero_4b41a1b18fd2a94e
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_d1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsPolarizedModel
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncToroidalGenericBoundaryOfSncBoundary
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Theorems.hex_b4.hex_31.Thm_GlobalTheory_LogKS_smooth_gen_iff
import Theorems.hex_82.hex_95.Thm_GlobalTheory_LogKS_snc_gen_iff
import Theorems.hex_21.hex_d0.Thm_GlobalTheory_Published_ToroidalForFanKS_exists_model_charts
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.Published
open GlobalTheory.LogKS GlobalTheory.MumfordChart
open GlobalTheory.Published.ToroidalForFanKS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
namespace GlobalTheory.Published.ToroidalForFanKS
theorem _root_.solution (hS : SiegelToroidalIntegral) (h : ToroidalForFanKS) : ToroidalCharts :=
  fun _ _ _ _ _ _ hr _ Xo c =>
    (h.exists_model_charts hS hr Xo c).imp fun _ a => ⟨smooth_gen_iff.2 a.1, snc_gen_iff.2 a.2.1, a.2.2.2⟩
end GlobalTheory.Published.ToroidalForFanKS
