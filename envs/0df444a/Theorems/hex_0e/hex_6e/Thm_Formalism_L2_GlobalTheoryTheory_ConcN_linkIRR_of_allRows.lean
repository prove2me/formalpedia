-- Prove2me | Theorems.hex_0e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_linkIRR_of_allRows
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_allRows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:41:44.966407+00:00
-- url     : https://prove2.me/theorems/0e6ebcd2-a22e-5a29-8017-b88634e8be93
-- title:
--   Conc N: link IRR of all Rows
-- statement:
--   The Conc N construction uses the link IRR of all Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L647-L655
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L647-L655

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders

theorem Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_allRows :
    ∀ (eps Cs c : ℝ), 0 < eps → eps ≤ 1 → 0 < c → ∀ (Fm : FamP eps),
      (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ A : AllRows (Fm.D x i),
        LabelCountGoodInjective A ∧
        CountAllRows A (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) ∧
        WeightAllRows A ∧
        SizesRec (Fm.D x i) x Fm.ez Cs) →
      LinkIRR Fm := by sorry
