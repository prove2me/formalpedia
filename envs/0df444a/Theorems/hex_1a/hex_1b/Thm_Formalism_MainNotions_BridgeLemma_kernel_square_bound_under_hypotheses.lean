-- Prove2me | Theorems.hex_1a.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_kernel_square_bound_under_hypotheses
-- name    : Formalism.MainNotions.BridgeLemma.kernel_square_bound_under_hypotheses
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:49:40.823806+00:00
-- url     : https://prove2.me/theorems/1a1baf17-7db7-5194-8efa-ad058250fa72
-- title:
--   Bridge Lemma: kernel square bound under hypotheses
-- statement:
--   The Bridge Lemma construction uses the kernel square bound under hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L369-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean#L369-L378

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Cnt
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.BridgeLemma.kernel_square_bound_under_hypotheses (h : NonGenericAndKTwoTheorems.FamilyNonIdentityTermSummability Fm) (Cg cb Cu cT CT C0 : ℝ) :
    OwnEv Fm fun C' Cl x i => Hyp0 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 →
      (∀ u : (Fm.D x i).what₂.Word,
        Summable (fun t : NonGenericAndKTwoTheorems.TermsPP (Fm.D x i) u u => (Fm.D x i).s.aTerm u u t.1) ∧
        hsNormSq (NonGenericAndKTwoTheorems.Kpp (Fm.D x i) u u) ≤ ((Fm.D x i).duS u : ℝ) *
          Real.exp (-(((Fm.D x i).R.k : ℝ) * (Fm.D x i).R.f * Real.log (Fm.D x i).R.k))) ∧
      ∀ u u' : (Fm.D x i).what₂.Word, u ≠ u' →
        ∀ t : (Fm.D x i).s.Term u u', (Fm.D x i).s.Gterm t = 0 → (Fm.D x i).s.aTerm u u' t = 0 := by sorry
