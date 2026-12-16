-- Prove2me | Theorems.hex_15.hex_8d.Thm_GlobalTheory_FlatModel_beta_sat
-- name    : GlobalTheory.FlatModel.beta_sat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:55:00.821429+00:00
-- url     : https://prove2.me/theorems/158d8a8c-4e4a-5f5c-93bf-75ab2b3830a6
-- title:
--   Flat Model: beta sat
-- statement:
--   The Flat Model construction uses the beta sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValueStatementHolds.lean#L159-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValueStatementHolds.lean#L159-L177

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_9c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluckerMinorsProportionalStatement
import Definitions.hex_0f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorOfIntegralMatrixStatement
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHolds
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open GlobalTheory GlobalTheory.FlatModel
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] [StarRing (𝓞 E)] (P : PtP E p)
variable {J : Type} [Fintype J] [DecidableEq J] {t s : J → P.V} {u : ℂ_[p]}
omit [NumberField E]

theorem GlobalTheory.FlatModel.beta_sat {χ : 𝓞 E →+* 𝓞_ℂ_[p]} (ht : ∀ i, t i ∈ P.latTSub χ) (hs : ∀ i, s i ∈ P.latT) (hu : ‖u‖ = 1)
    (hd : ∀ i j, P.pairV (s i) (t j) = if i = j then u else 0) (hsp : P.eigV χ ≤ Submodule.span ℂ_[p] (Set.range t))
    {m : ℕ} {w : Fin m → P.V} (hw : IsLatBasis ℂ_[p] (P.latTSub χ) w) :
    (∀ k i, ‖P.pairV (w k) (s i)‖ ≤ 1) ∧
      ∀ a : Fin m → ℂ_[p], (∀ i, ‖∑ k, a k * P.pairV (w k) (s i)‖ ≤ 1) → ∀ k, ‖a k‖ ≤ 1 := by sorry
