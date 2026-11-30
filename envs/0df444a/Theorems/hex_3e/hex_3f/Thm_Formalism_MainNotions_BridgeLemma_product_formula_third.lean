-- Prove2me | Theorems.hex_3e.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_product_formula_third
-- name    : Formalism.MainNotions.BridgeLemma.product_formula_third
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:25.056513+00:00
-- url     : https://prove2.me/theorems/3e3f1615-c68d-5b4a-b456-e0f6d8f2f8e7
-- title:
--   Bridge Lemma: product formula third
-- statement:
--   The Bridge Lemma construction uses the product formula third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L235-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L235-L256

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

theorem Formalism.MainNotions.BridgeLemma.product_formula_third (D : D7) (hdd : SzfNormDD D) (hgn : SzfNormG D) (hka : 0 < D.host.ka) (CA N T T' I : ℝ) (hI : 0 < I)
    (hTT : 0 < T * T')
    (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (hL : IsLatGLOB D L) (hba : ∀ v, (x v).b - (x v).a = I)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ D.R.rS) :
    (∏ v, LamPSz D CA CA N (kaV D (gE D) v) T T' (x v) i) / nrmHalf D (L.aaP i (D.R.rS + 2 - i)) =
      ∏ v, Sz.lamPrimeHat i CA D.host.ka N I (gg D) (gg D ^ D.R.m * supBe D D.host.ka T T' (x v)
        (Set.Icc (x v).a (x v).b)) (T * T') := by sorry
