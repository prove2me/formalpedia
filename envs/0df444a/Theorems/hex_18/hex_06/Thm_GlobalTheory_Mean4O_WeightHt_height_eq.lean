-- Prove2me | Theorems.hex_18.hex_06.Thm_GlobalTheory_Mean4O_WeightHt_height_eq
-- name    : GlobalTheory.Mean4O.WeightHt.height_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:55:53.360615+00:00
-- url     : https://prove2.me/theorems/18069304-06da-5d33-9e41-07cb91d0266b
-- title:
--   Weight Ht: height eq
-- statement:
--   The Weight Ht construction uses the height eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointHeightWeightedFiberSum.lean#L32-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointHeightWeightedFiberSum.lean#L32-L86

import Mathlib
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_ff.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightWeightedFiberSum
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_90.hex_aa.Thm_GlobalTheory_Mean4O_CoverHt_height_eq
import Theorems.hex_9e.hex_6e.Thm_GlobalTheory_Published_ArMix_fnB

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.WeightHt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)

theorem GlobalTheory.Mean4O.WeightHt.height_eq {u : ∀ σ : 𝓞 F →+* ℂ, CxPts V.p σ → ℝ} {hu : ∀ σ y, CxPts.CInfAt (u σ) y}
    {hc : ∀ σ σ', (Weight.ofFun (u σ)).IsConj (Weight.ofFun (u σ'))} {w : V.G}
    (hw : IsClosed ({w} : Set V.G)) {h : V.X → ℝ} (H : (fnB u hu hc).IsArithHeight h) :
    h (V.j w) = (∑ᶠ σ, ∑ᶠ y ∈ {y : CxPts V.p σ | y.1 (IsLocalRing.closedPoint ℂ) = V.j w}, u σ y) / 2 := by sorry
