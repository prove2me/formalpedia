-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisUnfold.integrable_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:07:00.176833+00:00
-- url     : https://prove2.me/submissions/fb0f63ce-7168-4b73-9a61-455fe9b3e440

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_75.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfAverage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisUnfold
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
namespace GlobalTheory.CompanionTheory.RgEisUnfold
theorem _root_.solution (μ : Measure K) [IsProbabilityMeasure μ] {F : K → (W →L[ℂ] W)}
    (hF : Continuous F) : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end GlobalTheory.CompanionTheory.RgEisUnfold
