-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovGraph.imageZ_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:15:02.793575+00:00
-- url     : https://prove2.me/submissions/6f35be53-638a-496d-b4fa-00b24883d67f

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_56.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEqStatement
import Definitions.hex_d9.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBlockFieldEqStatement
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ScaledCoordinatesValueAtPointStatement
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
import Definitions.hex_49.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPointStatement
import Definitions.hex_c2.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBaseBlockValueStatement
import Definitions.hex_0c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPointsStatement
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Theorems.hex_db.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_mConeMap_pair_inl
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {K' : Type} [Fintype K']
  {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph
theorem _root_.solution (a : (Σ k, ι k) → Ω) (b : (Σ k, ι' k) → Ω) :
    imageZ inlV (mCoordIdeal (pairV a b)) = mCoordIdeal a := by
  ext f
  show mConeMap (pairV a b) (rename inlV f) = 0 ↔ mConeMap a f = 0
  rw [mConeMap_pair_inl]
  exact (rename_injective _ Sum.inl_injective).eq_iff' (map_zero _)
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph
