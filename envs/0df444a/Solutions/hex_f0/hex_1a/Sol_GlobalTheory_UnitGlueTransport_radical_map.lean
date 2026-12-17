-- Prove2me | solution 1 for GlobalTheory.UnitGlueTransport.radical_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:47:59.405847+00:00
-- url     : https://prove2.me/submissions/a81164b7-0be4-4ff1-80b8-68f62fcbe373

import Mathlib
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNatCastRes
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitRatioOnChartOverlap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory.UnitGlue
open GlobalTheory GlobalTheory.UnitGlueTransport
namespace GlobalTheory.UnitGlueTransport
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) {a : R}
    (ha : a ∈ (Ideal.span {(p : R)}).radical) : f a ∈ (Ideal.span {(p : S)}).radical := by
  obtain ⟨n, hn⟩ := ha
  refine ⟨n, ?_⟩
  rw [Ideal.mem_span_singleton] at hn ⊢
  obtain ⟨c, hc⟩ := hn
  exact ⟨f c, by rw [← map_pow, hc, map_mul, map_natCast]⟩
end GlobalTheory.UnitGlueTransport
