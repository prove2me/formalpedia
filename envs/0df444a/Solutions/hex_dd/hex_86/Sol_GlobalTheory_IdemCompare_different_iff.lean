-- Prove2me | solution 1 for GlobalTheory.IdemCompare.different_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:52:24.350983+00:00
-- url     : https://prove2.me/submissions/a870f3c4-cf54-41fc-a009-448dea469fa1

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_57.hex_47.Thm_GlobalTheory_IdemCompare_trDual_ratBasis
import Theorems.hex_9b.hex_9f.Thm_GlobalTheory_IdemCompare_den_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (𝓞 E))
    (τ : E →+* C) :
    (∀ δ ∈ differentIdeal ℤ (𝓞 E), ∀ i, IsIntegral ℤ ((δ : E) * trDual (ratBasis b) i)) ↔
      DifferentClaim b τ := by
  rw [trDual_ratBasis]
  simp only [den_iff b τ]
  exact ⟨fun h R hR δ hδ => h δ hδ R hR, fun h δ hδ R hR => h R hR δ hδ⟩
end GlobalTheory.IdemCompare
