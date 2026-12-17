-- Prove2me | solution 1 for GlobalTheory.ShFam.AutPull.exists_auxiliary_data_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:43:23.251867+00:00
-- url     : https://prove2.me/submissions/8cab9d44-6417-4ce0-b12a-96e9498a8838

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncToroidalGenericBoundaryOfSncBoundary
import Definitions.hex_7f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedNullSetCharts
import Definitions.hex_c7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackRadiusData
import Theorems.hex_6b.hex_77.Thm_GlobalTheory_ShFam_AutPull_auxiliary_data_pullback_r
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AutPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} [SmoothOfRelativeDimension Dw.dim (genStr Z)]
namespace GlobalTheory.ShFam.AutPull
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F)
    (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) [SmoothOfRelativeDimension Dw.dim (genStr Z)] (T : Tw Z) (x : OddPrimesWithRootsOfUnity Z),
    ∃ x₁ : OddPrimesWithRootsOfUnity Z, ∀ σ y, x₁.r σ y = x.r σ (T.pt y) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ T x => ⟨auxiliary_data_pullback T x, auxiliary_data_pullback_r T x⟩
end GlobalTheory.ShFam.AutPull
