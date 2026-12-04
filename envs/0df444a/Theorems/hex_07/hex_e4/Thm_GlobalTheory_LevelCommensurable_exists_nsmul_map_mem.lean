-- Prove2me | Theorems.hex_07.hex_e4.Thm_GlobalTheory_LevelCommensurable_exists_nsmul_map_mem
-- name    : GlobalTheory.LevelCommensurable.exists_nsmul_map_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:31:28.92912+00:00
-- url     : https://prove2.me/theorems/07e4c4d5-61ec-5961-ab04-7b7811ed2f94
-- title:
--   Level Commensurable: exists nsmul map mem
-- statement:
--   The Level Commensurable construction uses the exists nsmul map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RamifiedFormsCommensurableOfUStableInjective.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RamifiedFormsCommensurableOfUStableInjective.lean#L13-L32

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_71.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedFormsCommensurableOfUStableInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCommensurable

theorem GlobalTheory.LevelCommensurable.exists_nsmul_map_mem {K V W : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    (A : Submodule (𝓞 K) W) (hA : A.FG) (L : Submodule (𝓞 K) V) (hL : Submodule.span K (L : Set V) = ⊤)
    (f : W →ₗ[K] V) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ A, n • f x ∈ L := by sorry
