-- Prove2me | Theorems.hex_34.hex_c4.Thm_P2M_GlobalTheory_EigArith_prj_pair_zero__8005dc6cc82d
-- name    : P2M_GlobalTheory_EigArith_prj_pair_zero__8005dc6cc82d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:28:50.314397+00:00
-- url     : https://prove2.me/theorems/34c4e636-de23-5cbd-88ba-3d96b711311b
-- title:
--   P2 M Global Theory Eig Arith prj pair zero  8005dc6cc82d: P2 M Global Theory Eig Arith prj pair zero  8005dc6cc82d
-- statement:
--   The P2 M Global Theory Eig Arith prj pair zero  8005dc6cc82d construction uses the P2 M Global Theory Eig Arith prj pair zero  8005dc6cc82d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L295-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L295-L303

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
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
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {F : Type} [Field F] [CharZero F] {N : ℕ}
omit [IsGalois ℚ E]

theorem P2M_GlobalTheory_EigArith_prj_pair_zero__8005dc6cc82d (A : 𝓞 E →+* Matrix (Fin N) (Fin N) F) (bar : 𝓞 E ≃+* 𝓞 E) (G : Matrix (Fin N) (Fin N) F)
    (hG : ∀ a, G * (A a)ᵀ = A (bar a) * G) (σ τ : E →+* F) (h : ¬ ∀ a : 𝓞 E, τ (a : E) = σ ((bar a : 𝓞 E) : E)) :
    prj A σ * G * (prj A τ)ᵀ = 0 := by sorry

alias «GlobalTheory».«EigArith».«prj_pair_zero'» := P2M_GlobalTheory_EigArith_prj_pair_zero__8005dc6cc82d
