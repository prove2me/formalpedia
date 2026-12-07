-- Prove2me | Theorems.hex_39.hex_0f.Thm_GlobalTheory_CompanionTheory_SpAlg_split_place_embeddings_norm
-- name    : GlobalTheory.CompanionTheory.SpAlg.split_place_embeddings_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:55.520982+00:00
-- url     : https://prove2.me/theorems/390fe926-f6bc-5c2f-9516-904454fb148c
-- title:
--   Sp Alg: split place embeddings norm
-- statement:
--   The Sp Alg construction uses the split place embeddings norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitPlaceEmbeddingProperties.lean#L53-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitPlaceEmbeddingProperties.lean#L53-L80

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_05.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpAlg
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.SpAlg.split_place_embeddings_norm : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (v : Pl) (w₁ w₂ : PlK K)
  [w₁.asIdeal.LiesOver v.asIdeal] [w₂.asIdeal.LiesOver v.asIdeal], w₁ ≠ w₂ →
    (∀ ξ : K, algebraMap (Qv v) (Kv K w₁) (dg1 v w₁ ξ) = algebraMap K (Kv K w₁) ξ) ∧
    (∀ ξ : K, algebraMap (Qv v) (Kv K w₂) (dg1 v w₂ ξ) = algebraMap K (Kv K w₂) ξ) ∧
    ∀ ξ : K, dg1 v w₁ ξ * dg1 v w₂ ξ = ((Algebra.norm ℚ ξ : ℚ) : Qv v) := by sorry
