-- Prove2me | Theorems.hex_34.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_fst_eq_of_mem_support_c3f01b8f5b17
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_fst_eq_of_mem_support_c3f01b8f5b17
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:58.376+00:00
-- url     : https://prove2.me/theorems/340019d8-b5d7-5c5a-a9d1-9e5ac5e0f278
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank fst eq of mem support c3f01b8f5b17: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank fst eq of mem support
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank fst eq of mem support c3f01b8f5b17 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank fst eq of mem support c3f01b8f5b17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L47-L52

import Mathlib
import Definitions.hex_99.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockSectionsRank
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_c8.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibre
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_dc.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockSectionsRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockSectionsRank
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_fst_eq_of_mem_support_c3f01b8f5b17 {f : MRing ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n))
    {c : (Σ k, ι k) →₀ ℕ} (hc : coeff c f ≠ 0) {p : Σ k, ι k} (hp : p ∈ c.support) : p.1 = k₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockSectionsRank».«fst_eq_of_mem_support» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_fst_eq_of_mem_support_c3f01b8f5b17
