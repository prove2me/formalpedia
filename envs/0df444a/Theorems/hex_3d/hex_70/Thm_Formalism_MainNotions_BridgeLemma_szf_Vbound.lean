-- Prove2me | Theorems.hex_3d.hex_70.Thm_Formalism_MainNotions_BridgeLemma_szf_Vbound
-- name    : Formalism.MainNotions.BridgeLemma.szf_Vbound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:59.315833+00:00
-- url     : https://prove2.me/theorems/3d7028dc-8e75-5b2f-8c1b-a8a85dad51aa
-- title:
--   Bridge Lemma: szf Vbound
-- statement:
--   The Bridge Lemma construction uses the szf Vbound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L492-L572
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L492-L572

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

theorem Formalism.MainNotions.BridgeLemma.szf_Vbound (D : D7) (hdd : SzfNormDD D) (hgn : SzfNormG D) (u u' : D.what₂.Word) (CA Ct I : ℝ) (K : ℕ)
    (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (hL : IsLatGLOB D L) (hI : 0 < I)
    (hba : ∀ v, (x v).b - (x v).a = I) (hCA : 1 ≤ CA) (hCt : 0 < Ct) (hka : 0 < D.host.ka)
    (hkapi : D.host.ka ≤ Real.pi) (hg1 : 1 ≤ gg D) (hN0 : 0 < NA D) (hCpi : CA * Real.pi * NA D / I ≤ 1)
    (hprod : ∏ τ, tV D u u' τ ≤ Ct)
    (hB : ∀ τ, 0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b) ∧
      gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b) ≤
        1 * tV D u u' τ * Real.sqrt (K : ℝ))
    (hB1 : ∀ τ, 0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1) ∧
      gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1) ≤
        1 * tV D u u' τ * Real.sqrt (K : ℝ) * Real.sqrt (NA D ^ 3 / D.s.Del)) :
    0 < ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ∧
    (ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ≤
        Ct * (CA * 1) ^ D.R.f * (Real.sqrt ((K : ℝ) * NA D ^ 3 / (D.s.Del : ℝ))) ^ D.R.f ∨
      ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ≤
        Ct * (CA * 1 * Real.sqrt (K : ℝ)) ^ D.R.f * (CA * Real.pi * NA D / I) ^ (2 * D.R.f) ∨
      ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ≤
        Ct * (CA * 1 * Real.sqrt (K : ℝ)) ^ D.R.f * (CA * Real.pi * NA D / I) ^ D.R.f ∨
      ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ≤
        Real.sqrt Ct * (Real.sqrt (Real.pi * CA * 1 * Real.sqrt (K : ℝ) / Real.sqrt (Tr D u * Tr D u'))) ^ D.R.f) := by sorry
