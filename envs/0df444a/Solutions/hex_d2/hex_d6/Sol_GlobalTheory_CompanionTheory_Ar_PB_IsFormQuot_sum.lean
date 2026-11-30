-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.IsFormQuot.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:21:40.39382+00:00
-- url     : https://prove2.me/submissions/177a27dd-f844-4430-8e56-e3c5225e57ad

import Mathlib
import Definitions.hex_d3.hex_db.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenericBlockMatrixIsBlockDiag
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Theorems.hex_81.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_zero
import Theorems.hex_f2.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
namespace GlobalTheory.CompanionTheory.Ar.PB
namespace IsFormQuot
theorem _root_.solution {α : Type} (A : Finset α) {f : α → Φ} (hf : ∀ a ∈ A, IsFormQuot y (f a)) :
    IsFormQuot y (∑ a ∈ A, f a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using IsFormQuot.zero
  | insert a A ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
end IsFormQuot
end GlobalTheory.CompanionTheory.Ar.PB
