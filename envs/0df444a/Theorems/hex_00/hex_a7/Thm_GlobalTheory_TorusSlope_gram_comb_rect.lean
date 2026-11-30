-- Prove2me | Theorems.hex_00.hex_a7.Thm_GlobalTheory_TorusSlope_gram_comb_rect
-- name    : GlobalTheory.TorusSlope.gram_comb_rect
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:05:35.486951+00:00
-- url     : https://prove2.me/theorems/00a7a682-c21a-5b55-886b-792ae387998f
-- title:
--   Torus Slope: gram comb rect
-- statement:
--   The Torus Slope construction uses the gram comb rect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLeHalfRankLogOfGramBound.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLeHalfRankLogOfGramBound.lean#L18-L26

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_d0.hex_46.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_DegStA
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_fa.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRankAdditiveExactStatement
import Definitions.hex_96.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonposStatement
import Definitions.hex_2a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeHalfRankLogOfGramBound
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
open GlobalTheory GlobalTheory.TorusSlope
open scoped Matrix

theorem GlobalTheory.TorusSlope.gram_comb_rect {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (h : HermFam K V) (σ : K →+* ℂ) {r n : ℕ} (e : Fin r → V) (c : Matrix (Fin r) (Fin n) K) :
    h.gram σ (fun j => ∑ i, c i j • e i) = (c.map σ)ᴴ * h.gram σ e * c.map σ := by sorry
