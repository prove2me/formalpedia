-- Prove2me | Theorems.hex_11.hex_8e.Thm_Formalism_MainNotions_BridgeLemma_product_formula_first
-- name    : Formalism.MainNotions.BridgeLemma.product_formula_first
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:24.199127+00:00
-- url     : https://prove2.me/theorems/118e8cc3-0230-56af-88c5-338655947e81
-- title:
--   Bridge Lemma: product formula first
-- statement:
--   The Bridge Lemma construction uses the product formula first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L208-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L208-L219

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField

theorem Formalism.MainNotions.BridgeLemma.product_formula_first (D : D7) (hdd : SzfNormDD D) (hgn : SzfNormG D) (hka : 0 < D.host.ka) (CA N T T' I : ℝ) (hI : 0 < I)
    (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (hL : IsLatGLOB D L) (hba : ∀ v, (x v).b - (x v).a = I)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ D.R.rS + 1) :
    (∏ v, xSz D CA CA N (kaV D (gE D) v) T T' (x v) i) / nrmHalf D (L.aaV i 1) =
      ∏ v, Sz.xHat i CA D.host.ka N I (gg D) (gg D ^ D.R.m * supBe D D.host.ka T T' (x v)
        (if i = 1 then Set.Icc (x v).a1 (x v).b1 else Set.Icc (x v).a (x v).b)) := by sorry
