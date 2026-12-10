-- Prove2me | Theorems.hex_2d.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_linkIRR_of_inputs
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_inputs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:21:36.976879+00:00
-- url     : https://prove2.me/theorems/2d796751-e3cc-5904-8882-2bbc15d64c30
-- title:
--   Conc N: link IRR of inputs
-- statement:
--   The Conc N construction uses the link IRR of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L475-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L475-L485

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
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_inputs :
    ∀ (eps Cs c : ℝ), 0 < eps → eps ≤ 1 → 0 < c → ∀ (Fm : FamP eps) (k : Type) [Field k]
      (HH : ∀ x, Fm.Ix x → Type) [∀ x i, AddCommGroup (HH x i)] [∀ x i, Module k (HH x i)]
      [∀ x i, FiniteDimensional k (HH x i)] (e₁ e₂ : ∀ x i, HH x i →ₗ[k] HH x i) (PP : ∀ x, Fm.Ix x → Fin 2 → ℝ),
      (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
        AllRowsRec (Fm.D x i) (HH x i) (e₁ x i) (e₂ x i) ∧
        CountRec (HH x i) (e₁ x i) (e₂ x i) (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) (PP x i) ∧
        WeightRec (Fm.D x i) (PP x i) ∧
        SizesRec (Fm.D x i) x Fm.ez Cs) →
      LinkIRR Fm := by sorry
