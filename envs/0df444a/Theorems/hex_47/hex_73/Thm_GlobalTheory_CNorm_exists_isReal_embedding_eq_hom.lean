-- Prove2me | Theorems.hex_47.hex_73.Thm_GlobalTheory_CNorm_exists_isReal_embedding_eq_hom
-- name    : GlobalTheory.CNorm.exists_isReal_embedding_eq_hom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:33:54.344876+00:00
-- url     : https://prove2.me/theorems/47734faa-fbdd-498c-86be-0d7fd306c586
-- title:
--   CNorm: exists is Real embedding eq hom
-- statement:
--   The CNorm construction uses the exists is Real embedding eq hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsRealEmbeddingEqHom.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsRealEmbeddingEqHom.lean#L12-L23

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_e9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormPrincipleOfIsCyclicStatement
import Definitions.hex_d3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeBaseChangePropertiesStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsRealEmbeddingEqHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.exists_isReal_embedding_eq_hom {F : Type} [Field F] (σ : F →+* ℝ) :
    ∃ (v : InfinitePlace F) (hv : v.IsReal), InfinitePlace.embedding_of_isReal hv = σ := by sorry
