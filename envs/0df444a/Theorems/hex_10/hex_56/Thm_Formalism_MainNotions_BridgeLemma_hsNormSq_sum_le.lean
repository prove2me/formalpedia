-- Prove2me | Theorems.hex_10.hex_56.Thm_Formalism_MainNotions_BridgeLemma_hsNormSq_sum_le
-- name    : Formalism.MainNotions.BridgeLemma.hsNormSq_sum_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:10.476791+00:00
-- url     : https://prove2.me/theorems/1056b5b0-7f84-5fed-b18c-d490b82e6c77
-- title:
--   Bridge Lemma: hs Norm Sq sum le
-- statement:
--   The Bridge Lemma construction uses the hs Norm Sq sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ParabolicSumAdmissibleOfParabolic.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ParabolicSumAdmissibleOfParabolic.lean#L42-L54

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass MeasureTheory Formalism.QuantumDeterminants
open scoped ENNReal InnerProductSpace
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.MainNotions.BridgeLemma.hsNormSq_sum_le {ι : Type} [Fintype ι] (a : ι → ℂ) (X : ι → (Wq →L[ℂ] Wp)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i, hsNormSq (X i) ≤ K) : hsNormSq (∑ i, a i • X i) ≤ K * (∑ i, ‖a i‖) ^ 2 := by sorry
