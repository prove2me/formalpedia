-- Prove2me | Theorems.hex_36.hex_dd.Thm_GlobalTheory_EigArith_pair_mem
-- name    : GlobalTheory.EigArith.pair_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:58.870213+00:00
-- url     : https://prove2.me/theorems/36dd8400-4c9a-5192-802f-f07d7da51e52
-- title:
--   Eig Arith: pair mem
-- statement:
--   The Eig Arith construction uses the pair mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L163-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L163-L191

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigArith
open Matrix
variable {F : Type} [Field F] (R : Subring F) {N : ℕ}

theorem GlobalTheory.EigArith.pair_mem {ι : Type} [Fintype ι] (A B : ι → Matrix (Fin N) (Fin N) F) (hA : ∑ σ, A σ = 1) (hB : ∑ σ, B σ = 1)
    {G : Matrix (Fin N) (Fin N) F} (hG : ∀ i j, G i j ∈ R) (c : ι → ι → Prop)
    (hz : ∀ σ τ, ¬ c σ τ → A σ * G * B τ = 0) (hf1 : ∀ σ τ τ', c σ τ → c σ τ' → τ = τ')
    (hf2 : ∀ σ σ' τ, c σ τ → c σ' τ → σ = σ') (Ψ : ι → Prop) (hΨ : ∀ σ τ, c σ τ → (Ψ σ ↔ ¬ Ψ τ))
    {σ τ : ι} {x y : Fin N → F} (hx : x ᵥ* A σ = x) (hx1 : Ψ σ → ∀ i, x i ∈ R)
    (hx2 : ¬ Ψ σ → ∃ z : Fin N → F, (∀ i, z i ∈ R) ∧ x = z ᵥ* A σ) (hy : B τ *ᵥ y = y) (hy1 : Ψ τ → ∀ i, y i ∈ R)
    (hy2 : ¬ Ψ τ → ∃ z : Fin N → F, (∀ i, z i ∈ R) ∧ y = B τ *ᵥ z) : x ⬝ᵥ G *ᵥ y ∈ R := by sorry
