-- Prove2me | Theorems.hex_09.hex_c8.Thm_GlobalTheory_VandermondeEmbeddingVanishing_exists_functional
-- name    : GlobalTheory.VandermondeEmbeddingVanishing.exists_functional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:34:12.290894+00:00
-- url     : https://prove2.me/theorems/09c84e48-600a-522e-9b16-0c1f0451f273
-- title:
--   Vandermonde Embedding Vanishing: exists functional
-- statement:
--   The Vandermonde Embedding Vanishing construction uses the exists functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfEmbeddings.lean#L25-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfEmbeddings.lean#L25-L47

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_03.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEmbeddings
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b7.hex_2d.Thm_GlobalTheory_ArtinKernel_exists_functional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.VandermondeEmbeddingVanishing

theorem GlobalTheory.VandermondeEmbeddingVanishing.exists_functional {T M Ω : Type} [CommRing T] [IsLocalRing T] [AddCommGroup M] [Module T M] [Field Ω]
    [Algebra (ResidueField T) Ω] [Algebra T Ω] [IsScalarTower T (ResidueField T) Ω] (ϖ : T)
    (hϖ : maximalIdeal T = Ideal.span {ϖ}) (z : M) (hz : ¬ ∃ y : M, z = ϖ • y) : ∃ lam : M →ₗ[T] Ω, lam z ≠ 0 := by sorry
