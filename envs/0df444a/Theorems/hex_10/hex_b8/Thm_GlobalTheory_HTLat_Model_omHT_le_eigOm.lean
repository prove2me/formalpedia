-- Prove2me | Theorems.hex_10.hex_b8.Thm_GlobalTheory_HTLat_Model_omHT_le_eigOm
-- name    : GlobalTheory.HTLat.Model.omHT_le_eigOm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:48.945086+00:00
-- url     : https://prove2.me/theorems/10b8c9b0-4f37-5780-8477-c03b8fb01bae
-- title:
--   Model: om HT le eig Om
-- statement:
--   The Model construction uses the om HT le eig Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPointGaussian.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPointGaussian.lean#L140-L142

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_ff.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPowPolAVPowPolOf
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMatrixOrderActionOnPower
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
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
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.Model
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
  [Algebra ℤ_[p] C] [IsAlgClosed C] [CharZero C]
variable {J : Type} [DecidableEq J] {σ : J → Λ →+* O} (h : IsSplitting (embC C σ))
variable [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem GlobalTheory.HTLat.Model.omHT_le_eigOm (i : J) : P.omHT h i ≤ (P.eigOm (σ i)).restrictScalars O := by sorry
