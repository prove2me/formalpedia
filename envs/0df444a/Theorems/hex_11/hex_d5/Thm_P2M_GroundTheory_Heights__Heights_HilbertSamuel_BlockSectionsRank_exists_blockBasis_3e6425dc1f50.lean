-- Prove2me | Theorems.hex_11.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_exists_blockBasis_3e6425dc1f50
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_exists_blockBasis_3e6425dc1f50
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:58.391138+00:00
-- url     : https://prove2.me/theorems/11d5a0ef-1868-5b4a-9e26-74db313a336c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank exists block Basis 3e6425dc1f50: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank exists block Basis 3e6425
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank exists block Basis 3e6425dc1f50 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Sections Rank exists block Basis 3e6425dc1f50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L150-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockSectionsRank.lean#L150-L175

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_exists_blockBasis_3e6425dc1f50 {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (k₀ : K) :
    ∃ (r : ℕ) (M : Matrix (Ix (Fin r)) (ι k₀) ℤ) (N : Matrix (ι k₀) (Ix (Fin r)) ℤ) (x : Ix (Fin r) → Ω),
      IsBlockImage y k₀ M N x ∧ LinearIndependent ℤ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockSectionsRank».«exists_blockBasis» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_exists_blockBasis_3e6425dc1f50
