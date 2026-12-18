-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.RelDim.smooth_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:27:46.29804+00:00
-- url     : https://prove2.me/submissions/0cfc1f0a-64bc-431f-9909-4cf19fe43572

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwist
import Definitions.hex_73.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothXF
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartMapLocalSystemStatement
import Definitions.hex_78.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartSmoothRelativeDimensionStatement
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpenStatement
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDimEqShimuraDimStatement
import Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_27.hex_c4.Thm_GlobalTheory_ShFam_Pad_RelDim_smooth_XF
import Theorems.hex_4b.hex_05.Thm_GlobalTheory_T_chart_smooth_relative_dimension
import Theorems.hex_f9.hex_52.Thm_GlobalTheory_T_exists_chart_map_local_system
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.RelDim
namespace GlobalTheory.ShFam.Pad.RelDim
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (Z : Mdl Y i₀)
    (hfull : ∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) (a : Fin Z.m) :
    SmoothOfRelativeDimension (Dw.dim + ∑ τ : E →+* ℂ, (Dw.mult τ).choose 2) (spMap (Z.alg a)) := by
  obtain ⟨g, hg, hs⟩ := GlobalTheory.T.exists_chart_map_local_system hp hW Z a
  haveI := GlobalTheory.T.chart_smooth_relative_dimension Z hfull a g hg
  haveI := smooth_XF (Xo Z.i.l) Z.i.c
  rw [← hs, add_comm]
  infer_instance
end GlobalTheory.ShFam.Pad.RelDim
