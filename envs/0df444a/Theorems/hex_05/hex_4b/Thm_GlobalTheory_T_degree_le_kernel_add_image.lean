-- Prove2me | Theorems.hex_05.hex_4b.Thm_GlobalTheory_T_degree_le_kernel_add_image
-- name    : GlobalTheory.T.degree_le_kernel_add_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:33:33.849844+00:00
-- url     : https://prove2.me/theorems/054b1579-785c-5d6f-be15-f3ad84489647
-- title:
--   T: degree le kernel add image
-- statement:
--   The T construction uses the degree le kernel add image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLeKernelAddImageStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLeKernelAddImageStatement.lean#L11-L12

import Mathlib
import Definitions.hex_4d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImage
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.degree_le_kernel_add_image : ∀ (K : Type) [Field K] [NumberField K] (m m' : ℕ) (h : HermFam K (Fin m → K)) (h' : HermFam K (Fin m' → K)) (q : (Fin m → K) →ₗ[K] (Fin m' → K)) (C : ℝ), 0 < C → ∀ W : Submodule (𝓞 K) (Fin m → K), W.FG → (∀ (σ : K →+* ℂ) (n : ℕ) (v : Fin n → Fin m → K), (∀ i, v i ∈ W) → ((C : ℂ) • h.gram σ v - h'.gram σ (q ∘ v)).PosSemidef) → deg h W ≤ deg h (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)) + deg h' (W.map (q.restrictScalars (𝓞 K))) + (latRank K (W.map (q.restrictScalars (𝓞 K))) : ℝ) / 2 * Real.log C := by sorry
